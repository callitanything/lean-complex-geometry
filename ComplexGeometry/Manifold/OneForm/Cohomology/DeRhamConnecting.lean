module

public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPullback
public import ComplexGeometry.Topology.Homology.MayerVietoris.Evaluation
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.MayerVietoris

/-!
# Periods of a form with primitives on two open sets

Let `U` and `V` be open sets that cover a manifold. If a closed form is `dα` on `U` and
`dβ` on `V`, its period on a homology class is the period of `α - β` on the image of the
class under the connecting map to `U ∩ V`. There is no sign.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry

open Singular

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] {U V : Opens M} {k : ℕ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] in
theorem coe_union_eq_univ_of_sup_eq_top (hUV : U ⊔ V = ⊤) : (U : Set M) ∪ V = Set.univ := by
  rw [← Opens.coe_sup, hUV, Opens.coe_top]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem mpullback_congr {N : Type} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ,E) ∞ N] {f g : N → M} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ g) (h : f = g) (σ : SmoothForm 𝓘(ℝ,E) M ℝ k) :
    SmoothForm.mpullback f hf σ = SmoothForm.mpullback g hg σ := by
  subst h
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Local primitives whose difference is closed glue to a closed form of the next degree. -/
theorem exists_closedForms_of_primitives (hUV : U ⊔ V = ⊤)
    (α : SmoothForm 𝓘(ℝ,E) U ℝ k) (β : SmoothForm 𝓘(ℝ,E) V ℝ k)
    (h : SmoothForm.mpullback (Opens.inclusion inf_le_left) (contMDiff_inclusion _) α -
      SmoothForm.mpullback (Opens.inclusion inf_le_right) (contMDiff_inclusion _) β ∈
        closedForms 𝓘(ℝ,E) (U ⊓ V : Opens M) k) :
    ∃ σ : closedForms 𝓘(ℝ,E) M (k + 1),
      SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ.val =
        mextDerivₗ 𝓘(ℝ,E) k α ∧
      SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal σ.val =
        mextDerivₗ 𝓘(ℝ,E) k β := by
  let d := Diffeomorph.ofTop (I := 𝓘(ℝ,E)) (n := ∞) (U ⊔ V) hUV
  obtain ⟨τ, hU, hV⟩ := exists_closedForms_mpullback_eq_mextDerivₗ α β h
  refine ⟨closedForms.mpullback d.symm d.symm.contMDiff (k + 1) τ, ?_, ?_⟩
  · rw [closedForms.coe_mpullback, ← hU]
    exact (LinearMap.congr_fun (SmoothForm.mpullback_comp (Subtype.val : U → M) d.symm
      contMDiff_subtypeVal d.symm.contMDiff) τ.val).symm.trans (mpullback_congr _ _
        (funext fun x ↦ Subtype.ext (Diffeomorph.coe_ofTop_symm_apply x.val)) _)
  · rw [closedForms.coe_mpullback, ← hV]
    exact (LinearMap.congr_fun (SmoothForm.mpullback_comp (Subtype.val : V → M) d.symm
      contMDiff_subtypeVal d.symm.contMDiff) τ.val).symm.trans (mpullback_congr _ _
        (funext fun x ↦ Subtype.ext (Diffeomorph.coe_ofTop_symm_apply x.val)) _)

/-- The period of a form given by local primitives, in every degree. -/
theorem deRhamPeriodEquiv_of_primitives (hUV : U ⊔ V = ⊤)
    [SigmaCompactSpace (U ⊓ V : Opens M)]
    (φ : closedForms 𝓘(ℝ,E) (U ⊓ V : Opens M) k)
    (α : SmoothForm 𝓘(ℝ,E) U ℝ k) (β : SmoothForm 𝓘(ℝ,E) V ℝ k)
    (h : SmoothForm.mpullback (Opens.inclusion inf_le_left) (contMDiff_inclusion _) α -
      SmoothForm.mpullback (Opens.inclusion inf_le_right) (contMDiff_inclusion _) β = φ.val)
    (σ : closedForms 𝓘(ℝ,E) M (k + 1))
    (hα : SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ.val =
      mextDerivₗ 𝓘(ℝ,E) k α)
    (hβ : SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal σ.val =
      mextDerivₗ 𝓘(ℝ,E) k β)
    (u : IntegralHomology M (k + 1)) :
    deRhamPeriodEquiv E M (k + 1) (deRhamCohomology.mk 𝓘(ℝ,E) (k + 1) σ) u =
      deRhamPeriodEquiv E (U ⊓ V : Opens M) k (deRhamCohomology.mk 𝓘(ℝ,E) k φ)
        (homologyBoundary U.isOpen V.isOpen (coe_union_eq_univ_of_sup_eq_top hUV) k u) := by
  let d := Diffeomorph.ofTop (I := 𝓘(ℝ,E)) (n := ∞) (U ⊔ V) hUV
  let τ := closedForms.mpullback d d.contMDiff (k + 1) σ
  have hσ : deRhamCohomology.map d.symm d.symm.contMDiff (k + 1)
      (deRhamCohomology.mk 𝓘(ℝ,E) (k + 1) τ) = deRhamCohomology.mk 𝓘(ℝ,E) (k + 1) σ := by
    have h₁ := deRhamCohomology.map_mk (d : (U ⊔ V : Opens M) → M) d.contMDiff (k + 1) σ
    have h₂ := LinearMap.congr_fun (deRhamCohomology.map_comp (d.symm : M → (U ⊔ V : Opens M)) d
      d.symm.contMDiff d.contMDiff (k + 1)) (deRhamCohomology.mk 𝓘(ℝ,E) (k + 1) σ)
    rw [LinearMap.comp_apply, h₁] at h₂
    refine h₂.symm.trans ?_
    refine (LinearMap.congr_fun (deRhamCohomology.map_congr
      (d.contMDiff.comp d.symm.contMDiff) contMDiff_id (funext d.apply_symm_apply) (k + 1))
        _).trans ?_
    rw [deRhamCohomology.map_id, LinearMap.id_apply]
  have hτU : SmoothForm.mpullback (Opens.inclusion le_sup_left) (contMDiff_inclusion _) τ.val =
      mextDerivₗ 𝓘(ℝ,E) k α := by
    rw [closedForms.coe_mpullback, ← hα]
    exact (LinearMap.congr_fun (SmoothForm.mpullback_comp (Opens.inclusion le_sup_left) d
      (contMDiff_inclusion _) d.contMDiff) σ.val).symm.trans (mpullback_congr _ _
        (funext fun x ↦ Diffeomorph.ofTop_apply (Opens.inclusion le_sup_left x)) _)
  have hτV : SmoothForm.mpullback (Opens.inclusion le_sup_right) (contMDiff_inclusion _) τ.val =
      mextDerivₗ 𝓘(ℝ,E) k β := by
    rw [closedForms.coe_mpullback, ← hβ]
    exact (LinearMap.congr_fun (SmoothForm.mpullback_comp (Opens.inclusion le_sup_right) d
      (contMDiff_inclusion _) d.contMDiff) σ.val).symm.trans (mpullback_congr _ _
        (funext fun x ↦ Diffeomorph.ofTop_apply (Opens.inclusion le_sup_right x)) _)
  have hδ := deRhamCohomology.mayerVietorisδ_mk (I := 𝓘(ℝ,E)) U V φ α β h τ hτU hτV
  have hm := deRhamHom_map_mayerVietorisδ 𝓘(ℝ,E) U V hUV k (deRhamCohomology.mk 𝓘(ℝ,E) k φ)
  rw [hδ] at hm
  have hr := realValues_cohomologyBoundary U.isOpen V.isOpen (coe_union_eq_univ_of_sup_eq_top hUV)
    (deRhamHom 𝓘(ℝ,E) (U ⊓ V : Opens M) k (deRhamCohomology.mk 𝓘(ℝ,E) k φ)) u
  refine Eq.trans ?_ hr
  rw [← hσ]
  exact congrArg (fun a ↦ realValues M (k + 1) a u) hm

end ComplexGeometry
