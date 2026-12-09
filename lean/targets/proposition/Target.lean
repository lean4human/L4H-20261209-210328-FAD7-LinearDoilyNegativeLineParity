import Mathlib

open scoped BigOperators

/-- The canonical unsigned Pauli matrix of a single binary label. -/
noncomputable def linearDoilyPauli (p : ZMod 2 × ZMod 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  if p.1 = 0 then (if p.2 = 0 then 1 else Z)
  else (if p.2 = 0 then X else Complex.I • (X * Z))

/-- The tensor product of the canonical local Pauli matrices. -/
noncomputable def linearDoilyObservable {N : ℕ} (v : Fin N → ZMod 2 × ZMod 2) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ j, linearDoilyPauli (v j) (x j) (y j)

/-- The binary symplectic pairing. -/
def linearDoilyB {N : ℕ} (v w : Fin N → ZMod 2 × ZMod 2) : ZMod 2 :=
  ∑ j, ((v j).1 * (w j).2 + (v j).2 * (w j).1)

/-- A four-dimensional binary subspace whose restricted pairing has zero radical. -/
def linearDoilyIsLinearDoily {N : ℕ}
    (U : Submodule (ZMod 2) (Fin N → ZMod 2 × ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) U = 4 ∧
    ∀ u ∈ U, (∀ w ∈ U, linearDoilyB u w = 0) → u = 0

/-- Projective points over the binary field are the nonzero vectors. -/
noncomputable def linearDoilyPoints {N : ℕ}
    (U : Submodule (ZMod 2) (Fin N → ZMod 2 × ZMod 2)) :
    Finset (Fin N → ZMod 2 × ZMod 2) := by
  classical
  exact Finset.univ.filter fun v => v ∈ U ∧ v ≠ 0

/-- Each isotropic line is an unordered triple of the form {u, v, u + v}. -/
noncomputable def linearDoilyLines {N : ℕ}
    (U : Submodule (ZMod 2) (Fin N → ZMod 2 × ZMod 2)) :
    Finset (Finset (Fin N → ZMod 2 × ZMod 2)) := by
  classical
  exact (linearDoilyPoints U).powerset.filter fun l =>
    l.card = 3 ∧ ∀ u ∈ l, ∀ v ∈ l, u ≠ v → u + v ∈ l ∧ linearDoilyB u v = 0

/-- The ordinary matrix product, independent of order on an isotropic line. -/
noncomputable def linearDoilyLineProduct {N : ℕ} (l : Finset (Fin N → ZMod 2 × ZMod 2)) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (l.toList.map linearDoilyObservable).prod

/-- A negative line has product minus the identity. -/
noncomputable def linearDoilyNegativeLines {N : ℕ}
    (U : Submodule (ZMod 2) (Fin N → ZMod 2 × ZMod 2)) :
    Finset (Finset (Fin N → ZMod 2 × ZMod 2)) := by
  classical
  exact (linearDoilyLines U).filter fun l => linearDoilyLineProduct l = -1

/-- Property (a) of §5.4 for every number of qubits N ≥ 2. -/
def wishpool_target_prop : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
    ∀ U : Submodule (ZMod 2) (Fin N → ZMod 2 × ZMod 2),
      linearDoilyIsLinearDoily U → Odd (linearDoilyNegativeLines U).card
