module
public import ComplexGeometry.LineBundle.Section.OfBundle
public import ComplexGeometry.LineBundle.Morphism.Iso
import ComplexGeometry.LineBundle.Presentation
public import ComplexGeometry.LineBundle.Pullback.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-!
# Pullback of holomorphic line bundles and their cocycles

A holomorphic map pulls a complex line bundle back to a holomorphic line
bundle. The cocycle formed from the pullback is isomorphic to the pullback of
the original cocycle. The isomorphism uses the same preferred coordinates.
Pullback of holomorphic sections is complex-linear and agrees with cocycle
pullback. The models, base spaces, and fibers may lie in arbitrary universes.
No compactness, separation, or finite-dimensionality is assumed.
-/

open ComplexGeometry Bundle FiberBundle TopologicalSpace Function
open scoped Manifold ContDiff Bundle Topology
public noncomputable section
namespace ComplexGeometry.LineCocycle

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (V : M → Type*) [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ,E)]
  {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] (f : ContMDiffMap 𝓘(ℂ,F) 𝓘(ℂ,E) N M ∞)

/-- Pullback fibers inherit the additive group of the original fibers. -/
instance (priority := low) pullbackAddCommGroup (x : N) : AddCommGroup ((f *ᵖ V) x) :=
  inferInstanceAs (AddCommGroup (V (f x)))

private theorem pullback_factor (x : N) : ∀ᶠ y in 𝓝 x,
    (ofBundle F (f *ᵖ V)).factor ((ofBundle F (f *ᵖ V)).indexAt y)
        ((ofBundle F (f *ᵖ V)).indexAt x) y =
      ((ofBundle E V).pullback f.contMDiff).factor
        (((ofBundle E V).pullback f.contMDiff).indexAt y)
        (((ofBundle E V).pullback f.contMDiff).indexAt x) y := by
  filter_upwards [(f.contMDiff.continuous.isOpen_preimage _ (trivializationAt ℂ V (f x)).open_baseSet).mem_nhds
      (mem_baseSet_trivializationAt ℂ V (f x))] with y hy
  change ((trivializationAt ℂ V (f y)).pullback f.toContinuousMap).coordChangeL ℂ
      ((trivializationAt ℂ V (f x)).pullback f.toContinuousMap) y 1 =
    (trivializationAt ℂ V (f y)).coordChangeL ℂ (trivializationAt ℂ V (f x)) (f y) 1
  rw [(trivializationAt ℂ V (f y)).coordChangeL_apply (trivializationAt ℂ V (f x))
      ⟨mem_baseSet_trivializationAt ℂ V (f y), hy⟩,
    ((trivializationAt ℂ V (f y)).pullback f.toContinuousMap).coordChangeL_apply' _]
  exacts [rfl, ⟨mem_baseSet_trivializationAt ℂ V (f y), hy⟩]

/-- Compare the cocycle of a pulled-back bundle with the pulled-back cocycle. -/
def ofBundlePullbackIso : (ofBundle F (f *ᵖ V)).Iso ((ofBundle E V).pullback f.contMDiff) :=
  (ofBundle F (f *ᵖ V)).isoOfFactorEq ((ofBundle E V).pullback f.contMDiff) (pullback_factor E V f)

omit [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ,E)] in
/-- Preferred coordinates agree on a pullback fiber. -/
theorem bundleCoord_pullback (x : N) (v : V (f x)) :
    bundleCoord (f *ᵖ V) x v = bundleCoord V (f x) v := by rfl

/-- The cocycle comparison acts as the identity on stored coordinates. -/
theorem ofBundlePullbackIso_apply (x : N) :
    (ofBundlePullbackIso E V f).hom.val x = 1 := by rfl

/-- Pull back holomorphic sections by a holomorphic map. -/
def pullbackBundleSections : ContMDiffSection 𝓘(ℂ,E) ℂ ∞ V →ₗ[ℂ]
    ContMDiffSection 𝓘(ℂ,F) ℂ ∞ (f *ᵖ V) where
  toFun s := ⟨fun x ↦ s (f x), by
    intro x
    apply (contMDiffAt_section_iff x).mpr
    have hs := (contMDiffAt_section_iff (f x)).mp (s.contMDiff (f x))
    exact hs.comp x (f.contMDiff x)⟩
  map_add' s t := by ext x; rfl
  map_smul' c s := by ext x; rfl

omit [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ,E)] in
/-- Pullback of a section acts by composition. -/
theorem pullbackBundleSections_apply (s : ContMDiffSection 𝓘(ℂ,E) ℂ ∞ V) (x : N) :
    pullbackBundleSections E V f s x = s (f x) := by rfl

/-- The section comparisons commute with pullback. -/
theorem ofBundlePullbackIso_sections (s : ContMDiffSection 𝓘(ℂ,E) ℂ ∞ V) :
    (ofBundlePullbackIso E V f).sectionsEquiv
        (ofBundleSectionsEquiv F (f *ᵖ V) (pullbackBundleSections E V f s)) =
      (ofBundle E V).pullbackSections f.contMDiff (ofBundleSectionsEquiv E V s) := by
  apply Subtype.ext
  funext x
  rw [Iso.sectionsEquiv_apply, ofBundlePullbackIso_apply, one_mul, pullbackSections_apply,
    ofBundleSectionsEquiv_apply, ofBundleSectionsEquiv_apply, pullbackBundleSections_apply]
  exact bundleCoord_pullback E V f x (s (f x))

end ComplexGeometry.LineCocycle
