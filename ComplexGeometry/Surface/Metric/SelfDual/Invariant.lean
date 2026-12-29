module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Wedge

/-!
# Invariance and positivity of a real two-form
-/

@[expose] public noncomputable section

open TauCeti Module exteriorPower TauCeti.AlmostComplexStructure
open scoped RealInnerProductSpace
namespace ComplexGeometry.SurfaceAnalysis.Hodge
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fact (finrank ℝ V = 4)] {e : OrthonormalBasis (Fin 4) ℝ V}
    {J : AlmostComplexStructure V} {o : Orientation ℝ V (Fin 4)}
    {hkl : 2 + 2 = finrank ℝ V}

theorem invariant_positive (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
    (he : e.toBasis.orientation = o) (β : V [⋀^Fin 2]→L[ℝ] ℝ)
    (ha : o.formHodgeStar hkl (β - alternatingFormEquiv V 2 J.kahlerForm) =
        -(β - alternatingFormEquiv V 2 J.kahlerForm)) :
    (∀ v w : V, β ![J v, J w] = β ![v,w]) ∧ ∃ v : V, 0 < β ![v,J v] := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V 2).surjective β
  rw [← map_sub, ← map_neg, o.formHodgeStar_alternatingFormEquiv] at ha
  have hx := (alternatingFormEquiv V 2).injective ha
  have hj := inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hd := lieMap_of_hodgeStar_eq_neg h₀ h₂ hkl he hx
  rw [map_sub, lieMap_kahlerForm, sub_zero] at hd
  constructor
  · simpa only [alternatingFormEquiv_apply] using
      (lieMap_eq_zero_iff_forall_inner_ιMulti_apply hj x).mp hd
  · have hh := inner_kahlerForm_eq_zero_of_hodgeStar_eq_neg h₀ h₂ hkl he hx
    rw [inner_sub_right, inner_kahlerForm_self hj, Fact.out (p := finrank ℝ V = 4),
      kahlerForm_eq_ιMulti_add_ιMulti h₀ h₂, real_inner_comm, inner_add_right] at hh
    by_contra! h
    have h0 := h (e 0)
    have h2 := h (e 2)
    rw [alternatingFormEquiv_apply, h₀] at h0
    rw [alternatingFormEquiv_apply, h₂] at h2
    norm_num at hh
    linarith

end ComplexGeometry.SurfaceAnalysis.Hodge
