module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# A finite dimensional test for the conductor of a subalgebra
-/

@[expose] public noncomputable section

open Function Module

namespace ComplexGeometry

variable {k A P : Type*} [Field k] [CommRing A] [CommRing P]
  [Algebra k A] [Algebra k P] (f : A →ₐ[k] P)

local notation "Q" => P ⧸ LinearMap.range (AlgHom.toLinearMap f)

/-- Split the vector space quotient and test a multiplier on one and on
the chosen lifts. The common kernel is independent of the splitting. -/
theorem exists_conductorTest :
    ∃ t : P →ₗ[k] (Q × (Q →ₗ[k] Q)), ∀ v,
      t v = 0 ↔ ∀ w, v * w ∈ Set.range f := by
  let N := LinearMap.range f.toLinearMap
  let q := N.mkQ
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr N.mkQ_surjective)
  let a : P →ₗ[k] (Q →ₗ[k] Q) :=
    { toFun := fun v ↦ q.comp ((LinearMap.mul k P v).comp s)
      map_add' := by
        intro v w
        apply LinearMap.ext
        intro z
        change q ((v + w) * s z) = q (v * s z) + q (w * s z)
        rw [add_mul, map_add]
      map_smul' := by
        intro c v
        apply LinearMap.ext
        intro z
        change q ((c • v) * s z) = c • q (v * s z)
        rw [smul_mul_assoc, map_smul] }
  have hq (u : P) : q u = 0 ↔ u ∈ Set.range f :=
    Submodule.Quotient.mk_eq_zero N
  refine ⟨q.prod a,fun v ↦ ?_⟩
  rw [LinearMap.prod_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨hv,ha⟩ w
    obtain ⟨x,hx⟩ := (hq v).mp hv
    have h₁ : w - s (q w) ∈ Set.range f := (hq _).mp (by
      rw [map_sub,← LinearMap.comp_apply,hs,LinearMap.id_apply,sub_self])
    obtain ⟨y,hy⟩ := h₁
    have h₂ : q (v * s (q w)) = 0 := LinearMap.congr_fun ha (q w)
    obtain ⟨z,hz⟩ := (hq _).mp h₂
    exact ⟨x * y + z, by rw [map_add, map_mul, hx, hy, hz, mul_sub, sub_add_cancel]⟩
  · intro h
    refine ⟨(hq v).mpr (by simpa using h 1), ?_⟩
    exact LinearMap.ext fun u ↦ (hq _).mpr (h (s u))

end ComplexGeometry
