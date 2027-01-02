module

import ComplexGeometry.Fibration.Stein.DiscRootFibers
import ComplexGeometry.Fibration.PuncturedDisc.RegularPuncturedRoot
import ComplexGeometry.Manifold.Extension.HolomorphicRootExtension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscTube

/-!
# A local connected factor over a disc with at most one critical value
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace UpperDisc

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {f : X → ℂ} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f)
  (hr : range f = Metric.ball (0 : ℂ) 1)

include hf hr

/-- For a map proper onto the disc with connected central fiber,
taking an appropriate root separates all components of nearby fibers. -/
theorem exists_connected_root [T2Space X] [PreconnectedSpace X]
    (hp : IsProperMap (Set.rangeFactorization f)) (hz : IsConnected (f ⁻¹' {0}))
    (hd : ∀ x, f x ≠ 0 → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x)) :
    ∃ (n : ℕ) (F : X → ℂ), 0 < n ∧ ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F ∧
      (∀ x, F x ^ n = f x) ∧ range F = Metric.ball (0 : ℂ) 1 ∧
      ∀ w, IsPreconnected (F ⁻¹' {w}) := by
  obtain ⟨n,hn,r,he,hc⟩ := exists_continuous_root_on_tube hf hr hp hd
  have he' (x : fiberTube hf.continuous disc) : (r x).val ^ n = f x.val :=
    congrArg Subtype.val (congrFun he x)
  have hh := (isAnalyticComplement_tube hf hr).dense (nonempty_tube hf hr)
  have hb (x : fiberTube hf.continuous disc) : ‖(r x).val‖ ≤ 1 := (r x).property.2.le
  obtain ⟨F,⟨hF,ha,hpow⟩,_⟩ := existsUnique_extension_of_continuous_root hf hh
    (mem_tube_iff_ne_zero hf hr) hn (continuous_subtypeVal.comp r.continuous) hb he'
  exact ⟨n,F,hn,hF,hpow,fibers_of_extension hf hr hn hpow ha hz hc⟩

end UpperDisc

end ComplexGeometry
