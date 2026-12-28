module

public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# The first syzygy of an injective resolution in an abelian category
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

namespace DirectImage

variable {C : Type*} [Category C] [Abelian C] {F : C}
  (J : InjectiveResolution F)

/-- The first cocycles before applying the direct image functor. -/
abbrev firstCycles := (J.cocomplex.sc' 0 1 2).cycles

abbrev toFirstCycles : J.cocomplex.X 0 ⟶ firstCycles J :=
  (J.cocomplex.sc' 0 1 2).toCycles

theorem firstSyzygyRow_zero : J.ι.f 0 ≫ toFirstCycles J = 0 := by
  apply (cancel_mono (J.cocomplex.sc' 0 1 2).iCycles).1
  rw [Category.assoc, ShortComplex.toCycles_i, zero_comp]
  exact J.ι_f_zero_comp_complex_d

def firstSyzygyRow : ShortComplex C :=
  ShortComplex.mk (J.ι.f 0) (toFirstCycles J) (firstSyzygyRow_zero J)

theorem firstSyzygyRow_shortExact : (firstSyzygyRow J).ShortExact := by
  have he : Epi (toFirstCycles J) := (J.exact_succ 0).epi_toCycles
  have hm : Mono (J.ι.f 0) := inferInstance
  let T : ShortComplex C := ShortComplex.mk _ _ J.ι_f_zero_comp_complex_d
  let φ : firstSyzygyRow J ⟶ T := {
    τ₁ := 𝟙 _
    τ₂ := 𝟙 _
    τ₃ := (J.cocomplex.sc' 0 1 2).iCycles
    comm₁₂ := by simp [firstSyzygyRow, T]
    comm₂₃ := by simp [firstSyzygyRow, T, toFirstCycles, ShortComplex.toCycles_i] }
  let : Epi φ.τ₁ := by change Epi (𝟙 F); infer_instance
  let : IsIso φ.τ₂ := by change IsIso (𝟙 (J.cocomplex.X 0)); infer_instance
  let : Mono φ.τ₃ := by change Mono (J.cocomplex.sc' 0 1 2).iCycles; infer_instance
  have hex : (firstSyzygyRow J).Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr J.exact₀
  exact ShortComplex.ShortExact.mk' hex hm he

end DirectImage

end ComplexGeometry
