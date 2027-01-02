module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Length of a quotient computed from two surjections
-/

@[expose] public noncomputable section

open Function Module

namespace ComplexGeometry

variable {k V W T U : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup T] [Module k T] [AddCommGroup U] [Module k U]

/-- If the kernel of a quotient on the ambient space is the range of a map,
one can calculate the length after quotienting by a smaller subspace from
a presentation of its inverse image. Neither ambient space has to be finite. -/
theorem finiteDimensional_finrank_subquotient (P : Submodule k W)
    (f : V →ₗ[k] W) (g : V →ₗ[k] T) (q : W →ₗ[k] U)
    (hg : Surjective g) (hq : Surjective q) (h : LinearMap.ker q = LinearMap.range f)
    (hp : P ≤ LinearMap.ker q) (he : ∀ z, f z ∈ P ↔ g z = 0)
    [FiniteDimensional k T] [FiniteDimensional k U] :
    FiniteDimensional k (W ⧸ P) ∧ finrank k (W ⧸ P) = finrank k T + finrank k U := by
  let d := P.liftQ q hp
  let m := P.mkQ.comp f
  have hd : Surjective d := by
    intro z
    obtain ⟨v,rfl⟩ := hq z
    exact ⟨P.mkQ v,rfl⟩
  have hm : LinearMap.ker m = LinearMap.ker g := by
    ext z
    change Submodule.Quotient.mk (f z) = (0 : W ⧸ P) ↔ g z = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact he z
  have hk : LinearMap.ker d = LinearMap.range m := by
    ext r
    obtain ⟨w,rfl⟩ := P.mkQ_surjective r
    change w ∈ LinearMap.ker q ↔ ∃ z, P.mkQ (f z) = P.mkQ w
    constructor
    · rw [h]
      rintro ⟨z,rfl⟩
      exact ⟨z,rfl⟩
    · rintro ⟨z,hz⟩
      have hz' : q (f z) = q w := congrArg d hz
      rw [LinearMap.mem_ker,← hz']
      exact (show f z ∈ LinearMap.ker q by rw [h]; exact ⟨z,rfl⟩)
  let e := (m.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hm)).trans
    (g.quotKerEquivOfSurjective hg)
  have : FiniteDimensional k (LinearMap.ker d) := by
    rw [hk]
    exact e.symm.finiteDimensional
  have := Module.Finite.of_exact (LinearMap.exact_subtype_ker_map d) hd
  refine ⟨this,?_⟩
  have hdim := d.finrank_range_add_finrank_ker
  rw [hk,e.finrank_eq,LinearMap.range_eq_top.mpr hd,finrank_top,add_comm] at hdim
  exact hdim.symm

end ComplexGeometry
