module

import ComplexGeometry.Fibration.Sphere.Canonical.PullbackRange
import ComplexGeometry.LineBundle.Picard.CountableSupport
import ComplexGeometry.Fibration.DirectImage.DirectEvaluationSupport
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
import Mathlib.Algebra.CharZero.Infinite

/-!
# Countability of classes trivial over the regular part of a fibration
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E F : Type*} {M ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [PreconnectedSpace M]
  {p : M → RiemannSphere} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  {S : Set RiemannSphere} (hs : S.Finite)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hconn : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))

include hp hpr hs hconn in
theorem countable_picardClasses_trivialOnRegularFibers {I : Type*}
    (L : I → LineCocycle E M ι)
    (ht : ∀ i b, ∀ hb : b ∉ S, (L i).IsTrivialOnRegularFiber e hp b (hd b hb)) :
    (Set.range fun i ↦ (L i).picardClass).Countable := by
  have hn : Sᶜ.Nonempty := hs.infinite_compl.nonempty
  let U : Opens RiemannSphere := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩
  have hU : (fiberTube hp.continuous U : Set M).Nonempty := by
    obtain ⟨b, hb⟩ := hn
    obtain ⟨x, hx⟩ := (hconn b hb).nonempty
    refine ⟨x, ?_⟩
    change p x ∈ Sᶜ
    have hxb : p x = b := hx
    simpa [hxb] using hb
  have hdisc : IsDiscrete (U : Set RiemannSphere)ᶜ := by simpa [U] using hs.isDiscrete
  have hZ : IsAnalyticHypersurface E (p ⁻¹' S) := by
    simpa [U] using isAnalyticHypersurface_fiberTube hp hdisc hU
  have hk : IsCompact (p ⁻¹' S) := hpr.isCompact_preimage hs.isCompact
  have htcount := hZ.countable_effectiveOn hk
  apply (RiemannSphere.countable_pullback_mul hp htcount).mono
  rintro _ ⟨i, rfl⟩
  obtain ⟨A, K, v, hv, hvS, he⟩ :=
    LineCocycle.exists_effective_factor_off_discrete e hp hpr hs.isClosed hs.isDiscrete hd hconn (ht i) hn
  refine ⟨A.picardClass, K.picardClass, ?_, ?_⟩
  · exact PicardGroup.mem_effectiveOn hv hvS
  · simpa only [PicardGroup.pullback_picardClass] using he

end ComplexGeometry
