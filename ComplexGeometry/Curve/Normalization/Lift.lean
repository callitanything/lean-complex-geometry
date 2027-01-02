module

public import ComplexGeometry.Curve.Normalization.Basic
import ComplexGeometry.Manifold.Immersion.ImmersionRetraction
import ComplexGeometry.Manifold.PuncturedSpace.PuncturedLift
import ComplexGeometry.Curve.Removable.RemovableCurveMap
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.Topology.Map.Finite.FiniteFiberLimit

/-!
# The lifting property of the normalization of a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] {A : Type} [TopologicalSpace A]
  [ChartedSpace ℂ A] [IsManifold 𝓘(ℂ) ∞ A] {f : A → X} {a : A}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f)

include h hf

omit [T2Space B] [IsManifold 𝓘(ℂ) ∞ A] in
theorem contMDiffAt_lift_of_smooth {g : A → B} (hg : i ∘ g = f)
    (ha : IsHolomorphicSliceAt ℂ ℂ E S (f a)) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g a := by
  subst f
  have hc : ContinuousAt g a :=
    tendsto_of_unique_fiber h.proper.isClosedMap (hf a).continuousAt.tendsto (h.unique _ ha)
  obtain ⟨r,_,hr,he⟩ := exists_local_leftInverse_of_injective_mfderiv h.holomorphic (h.immersion _ ha)
  apply (hr.comp a (hf a)).congr_of_eventuallyEq
  filter_upwards [hc.eventually he] with z hz
  exact hz.symm

/-- A parametrized curve that lies in the smooth locus outside a discrete
set lifts uniquely, without any assumption of injectivity on the source. -/
theorem existsUnique_lift (hs : ∀ a, f a ∈ S)
    (hr : ∀ a, ∀ᶠ z in 𝓝[≠] a, IsHolomorphicSliceAt ℂ ℂ E S (f z)) :
    ∃! g : A → B, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g ∧ i ∘ g = f := by
  choose u hu using fun z ↦ h.exists_point (hs z)
  have hu' : i ∘ u = f := funext hu
  have hl (c : A) : ∃ b, i b = f c ∧ Tendsto u (𝓝[≠] c) (𝓝 b) := by
    apply exists_punctured_limit_of_finite_fiber h.proper (h.finite _)
    · filter_upwards [hr c] with z hz
      exact (h.contMDiffAt_lift_of_smooth hf hu' hz).continuousAt
    · rw [hu']
      exact (hf c).continuousAt.continuousWithinAt
  choose g hg hg' using hl
  have heq {v : A → B} (hv : i ∘ v = f) (c : A) : u =ᶠ[𝓝[≠] c] v := by
    filter_upwards [hr c] with z hz
    have hr' : IsHolomorphicSliceAt ℂ ℂ E S (i (v z)) :=
      (show i (v z) = f z from congrFun hv z).symm ▸ hz
    exact h.unique _ hr' _ ((hu z).trans (congrFun hv z).symm)
  refine ⟨g,⟨?_,funext hg⟩,?_⟩
  · intro c
    apply contMDiffAt_map_of_punctured_curve
    · filter_upwards [hr c] with z hz
      exact h.contMDiffAt_lift_of_smooth hf (funext hg) hz
    · exact continuousAt_iff_punctured_nhds.mpr ((hg' c).congr' (heq (funext hg) c))
  · rintro v ⟨hv,hv'⟩
    funext c
    have : (𝓝[≠] c).NeBot := nhdsNE_neBot_curve c
    exact tendsto_nhds_unique (hv c).continuousAt.continuousWithinAt ((hg' c).congr' (heq hv' c))

end IsCurveNormalization

end ComplexGeometry
