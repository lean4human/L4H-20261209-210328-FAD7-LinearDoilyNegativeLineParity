-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Contextuality.LinearDoilyNegativeLineParity

open D5.S3.Quantum.Contextuality.LinearDoilyNegativeLineParity
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence

private theorem linearDoilyPauli_eq (p : ZMod 2 × ZMod 2) :
    linearDoilyPauli p = pauliMatrix (canonicalLabel p) := by
  by_cases hx : p.1 = 0 <;> by_cases hz : p.2 = 0 <;>
    simp only [linearDoilyPauli, canonicalLabel, hx, hz, if_true, if_false] <;> rfl

private theorem linearDoilyObservable_eq (N : ℕ) :
    @linearDoilyObservable N = @observable N := by
  funext v
  simp only [linearDoilyObservable, observable, wordOp, tensorOp, linearDoilyPauli_eq]

private theorem linearDoilyLineProduct_eq {N : ℕ} (l : Finset (Fin N → ZMod 2 × ZMod 2)) :
    linearDoilyLineProduct l = lineProduct l := by
  unfold linearDoilyLineProduct lineProduct
  rw [linearDoilyObservable_eq N]

private theorem linearDoilyNegativeLines_eq {N : ℕ}
    (U : Submodule (ZMod 2) (Fin N → ZMod 2 × ZMod 2)) :
    linearDoilyNegativeLines U = negativeLines U := by
  classical
  apply Finset.ext
  intro l
  simp only [linearDoilyNegativeLines, negativeLines, Finset.mem_filter,
    linearDoilyLineProduct_eq, linearDoilyLines, lines, linearDoilyPoints, points,
    linearDoilyB, B] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro N hN U hU
  have hU' : IsLinearDoily U := by
    simpa only [linearDoilyIsLinearDoily, IsLinearDoily, linearDoilyB, B] using hU
  rw [linearDoilyNegativeLines_eq]
  exact result N hN U hU'
