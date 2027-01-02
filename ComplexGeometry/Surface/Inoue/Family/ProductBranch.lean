module

public import ComplexGeometry.Surface.Inoue.FiberwiseInoue
import ComplexGeometry.Surface.Inoue.Period.SliceGerm
import ComplexGeometry.Topology.FiberBundle.Exact.ProductCoverSlice
import ComplexGeometry.Surface.Inoue.Family.Branch
public import ComplexGeometry.Surface.Inoue.Map.Equations
import ComplexGeometry.Topology.Covering.Quotient.QuotientPullback
import ComplexGeometry.Topology.FiberBundle.LocalProduct.TubeHomeomorph

/-!
# The local coordinate on a topologically trivial family
-/

public section

open Function Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

variable {E F M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] {π : M → B}
  (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ π)
  (hpr : IsProperMap π) (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x))

variable {A : ∀ b, EmbeddedAtlas F E (π ⁻¹' {b})}

include e hp hpr hd

theorem hasInoueBranchAt_of_marking {T G : Type*} [TopologicalSpace T]
    [Group G] [MulAction G T] {p : T → M} (hq : IsQuotientCoveringMap p G)
    (H : IsInoueFiberCover p A) (x : M) : HasInoueBranchAt A x := by
  let D := CoverBranches.ofQuotient hq
  obtain ⟨V,ρ,w,hb,hr,hw,ha⟩ := D.exists_inoue_coordinate H e hp hpr hd (π x)
  refine ⟨w ∘ D.lift x,?_⟩
  filter_upwards [(D.domain x).isOpen.eventually_mem (D.mem x),
    hp.continuous.continuousAt.preimage_mem_nhds (V.isOpen.mem_nhds hb)] with y hy hy'
  let := (A (π y)).chartedSpace
  let := (A (π y)).isManifold
  let := H.simplyConnected (π y)
  exact ⟨ha x y hy hy', (hw _ hy').isInoueGerm hr.hasTranslation (x := ⟨y,rfl⟩) hy⟩

theorem hasInoueBranchAt_of_product {X : Type*} [TopologicalSpace X]
    (u : M ≃ₜ B × X) (hu : ∀ y, (u y).1 = π y)
    (H : ∀ b, letI := (A b).chartedSpace; IsInoueSurface F (π ⁻¹' {b}))
    (x : M) : HasInoueBranchAt A x := by
  let := (A (π x)).chartedSpace
  obtain ⟨_,G,q,_,hq,_⟩ := H (π x)
  let i := fiberHomeomorphOfProduct u hu (π x)
  let r := i ∘ q
  have hr : IsQuotientCoveringMap r G :=
    { toIsQuotientMap := i.isQuotientMap.comp hq.toIsQuotientMap
      continuous_const_smul := hq.continuous_const_smul
      apply_eq_iff_mem_orbit := i.injective.eq_iff.trans hq.apply_eq_iff_mem_orbit
      disjoint := hq.disjoint }
  let v := Prod.snd ∘ u
  let := pullbackCoverAction hr v
  have hc := isQuotientCoveringMap_pullback hr (continuous_snd.comp u.continuous)
  exact hasInoueBranchAt_of_marking e hp hpr hd hc
    ⟨H,simplyConnected_pullback_fibers u hr.continuous hu⟩ x

end ComplexGeometry
