module

import ComplexGeometry.Fibration.RegularValue.CodiscreteRegular
import ComplexGeometry.Curve.Removable.RemovableCurveMap
import ComplexGeometry.Manifold.Submersion.Kernel
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
import ComplexGeometry.Manifold.Submersion.SubmersionSection

/-!
# Testing holomorphic functions by composition with a surjection

An open surjection or a closed surjection detects holomorphicity.
Neither criterion requires properness or connectedness of fibers. The function downstairs is
already specified.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {U : Set B} {g : B → ℂ}

include hp

/-- A regular lift suffices for a local holomorphicity test. -/
theorem contMDiffAt_of_comp_of_surjective_mfderiv {x : M}
    (hx : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g ∘ p) x) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g (p x) := by
  let L : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x
  have hL : Surjective L := hx
  obtain ⟨e'⟩ := nonempty_linearEquiv_ker_prod L hL
  obtain ⟨V, σ, hxV, hσ, hsm, hright⟩ := exists_local_section_of_surjective_mfderiv e' hp hx
  have hσ' := (hsm (p x) hxV).contMDiffAt (V.isOpen.mem_nhds hxV)
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ ((g ∘ p) ∘ σ) (p x) := by
    have h' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g ∘ p) (σ (p x)) := by
      simpa only [hσ] using h
    exact h'.comp _ hσ'
  apply hc.congr_of_eventuallyEq
  filter_upwards [V.isOpen.mem_nhds hxV] with y hy
  simp [hright y hy]

/-- A holomorphic open surjection onto a curve detects holomorphic functions. Properness is not
required. No global countability or separation condition is imposed on the source or base. -/
theorem contMDiffOn_comp_curve_iff
    (ho : IsOpenMap p) (hs : Surjective p) (hU : IsOpen U) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g ∘ p) (p ⁻¹' U) ↔
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ g U := by
  constructor
  · intro h
    have hpre : IsOpen (p ⁻¹' U) := hU.preimage hp.continuous
    have hc : ContinuousOn g U :=
      ((ho.isQuotientMap hp.continuous hs).continuousOn_isOpen_iff hU).mpr h.continuousOn
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    apply (contMDiffAt_of_punctured_curve ?_
      ((hc (p x) hy).continuousAt (hU.mem_nhds hy))).contMDiffWithinAt
    obtain ⟨V, hV, hVopen, hxV⟩ := mem_nhds_iff.mp (eventually_eq_of_critical_curve hp x)
    have himage : p '' V ∈ 𝓝 (p x) := ho.image_mem_nhds (hVopen.mem_nhds hxV)
    filter_upwards [mem_nhdsWithin_of_mem_nhds himage, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy)] with z hz hne hzU
    obtain ⟨w, hw, rfl⟩ := hz
    have hwreg : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p w) := by
      by_contra hn
      exact hne (hV hw hn)
    exact contMDiffAt_of_comp_of_surjective_mfderiv hp hwreg
      ((h w hzU).contMDiffAt (hpre.mem_nhds hzU))
  · intro h
    exact h.comp hp.contMDiffOn (fun _ hx ↦ hx)

/-- A holomorphic closed surjection onto a curve detects holomorphic functions. No global
countability or separation condition is imposed on the source or base. -/
theorem contMDiffOn_comp_curve_iff_of_isClosedMap
    (hs : Surjective p) (hclosed : IsClosedMap p) (hU : IsOpen U) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g ∘ p) (p ⁻¹' U) ↔
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ g U := by
  constructor
  · intro h
    have hpre : IsOpen (p ⁻¹' U) := hU.preimage hp.continuous
    have hc : ContinuousOn g U :=
      ((hclosed.isQuotientMap hp.continuous hs).continuousOn_isOpen_iff hU).mpr h.continuousOn
    intro y hy
    apply (contMDiffAt_of_punctured_curve ?_ ((hc y hy).continuousAt (hU.mem_nhds hy))).contMDiffWithinAt
    have hregular := mem_codiscrete_iff_forall_mem_nhdsNE.mp
      (eventually_regularValue_curve hp hclosed) y
    filter_upwards [hregular, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy)] with z hz hzU
    obtain ⟨x, rfl⟩ := hs z
    exact contMDiffAt_of_comp_of_surjective_mfderiv hp (hz x rfl)
      ((h x hzU).contMDiffAt (hpre.mem_nhds hzU))
  · intro h
    exact h.comp hp.contMDiffOn (fun _ hx ↦ hx)

end ComplexGeometry
