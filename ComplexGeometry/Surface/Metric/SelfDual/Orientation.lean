module

public import ComplexGeometry.Surface.Metric.SelfDual.Invariant
public import ComplexGeometry.Surface.Period.Pointwise.Volume
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis

/-!
# An orientation compatible with the metric
-/

@[expose] public noncomputable section

open TauCeti Module Complex ComplexGeometry.SurfaceAnalysis.Pointwise Bundle
open scoped RealInnerProductSpace Manifold ContDiff TauCeti.ComplexManifold
namespace ComplexGeometry.SurfaceAnalysis.Hodge
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 810000

theorem orient (h : finrank ℂ E = 2) (b : Basis (Fin 4) ℝ E)
    (h₀ : I • b 0 = b 1) (h₂ : I • b 2 = b 3) :
    b.orientation =
      Orientation.reindex ℝ E (finCongr (show 2 * finrank ℂ E = 4 by omega))
        (complexOrientation E) := by
  let v : Fin 2 → E := ![b 0, b 2]
  let S := Submodule.span ℂ (Set.range v)
  have hs : (⊤ : Submodule ℂ E) ≤ S := by
    have h0 : b 0 ∈ S := Submodule.subset_span (Set.mem_range_self (f:=v) 0)
    have h2 : b 2 ∈ S := Submodule.subset_span (Set.mem_range_self (f:=v) 1)
    have hr : ⊤ ≤ S.restrictScalars ℝ := by
      rw [← b.span_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      change b i ∈ S
      fin_cases i
      · exact h0
      · exact h₀ ▸ S.smul_mem I h0
      · exact h2
      · exact h₂ ▸ S.smul_mem I h2
    exact fun x _ ↦ hr (Submodule.mem_top (x:=x))
  let c := basisOfTopLeSpanOfCardEqFinrank v hs (by simp [h])
  have he : realBasis c = b := by
    apply DFunLike.ext
    intro i
    rw [realBasis_apply]
    simp only [c, coe_basisOfTopLeSpanOfCardEqFinrank]
    fin_cases i <;> simp [v,h₀,h₂]
  exact he ▸ realBasis_orientation c h

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E M

theorem compatible (h : finrank ℂ E = 2)
    (hg : ∀ (x : M) (v w : TangentSpace R x), ⟪J x v,J x w⟫ = ⟪v,w⟫) :
    (J).IsCompatibleOrientation (surfaceOrientation E M h) := by
  rw [SmoothAlmostComplexStructure.isCompatibleOrientation_iff]
  intro x
  let o := surfaceOrientation E M h
  let _ := o.fact_finrank_tangentSpace x
  let A := (J).almostComplexStructureAt x
  have hn : ∀ v, ‖A v‖ = ‖v‖ := by
    intro v
    rw [← Real.sqrt_sq (norm_nonneg (A v)), ← Real.sqrt_sq (norm_nonneg v),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [A, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact congrArg Real.sqrt (hg x v v)
  obtain ⟨e,he⟩ := A.exists_adapted_orthonormalBasis hn 2 (by exact Fact.out)
  have hp : J x (e 0) = e 1 := by simpa only [A, SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using! (he 0).symm
  have hq : J x (e 2) = e 3 := by simpa only [A, SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using! (he 1).symm
  refine ⟨e,?_,hp,hq⟩
  rw [orientation_at]
  let v : Fin 4 → E := fun i ↦ e i
  have hp' : (I • v 0) = e 1 := (SmoothAlmostComplexStructure.ofComplexManifold_apply (E:=E) (M:=M) x (e 0)).symm.trans hp
  have hq' : (I • v 2) = e 3 := (SmoothAlmostComplexStructure.ofComplexManifold_apply (E:=E) (M:=M) x (e 2)).symm.trans hq
  exact orient h e.toBasis hp' hq'

end ComplexGeometry.SurfaceAnalysis.Hodge
