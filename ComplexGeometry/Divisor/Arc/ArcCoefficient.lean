module

public import ComplexGeometry.Fibration.Tube.Section.TubeGerm
import ComplexGeometry.AnalyticSet.Arc.DetectingArc
import ComplexGeometry.Curve.Map.PuncturedImage
public import ComplexGeometry.Curve.Germ.CurveOrder
import ComplexGeometry.Fibration.Curve.PulledParameter

/-!
# Reading a section on shrinking tubes along an arc

Work in one fixed frame at the center of the arc. The projection of
the arc may ramify and must detect the full punctured germ downstairs.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {U V : Opens B} {b : B} {c : ℂ → M}

/-- Coefficient on the arc in the frame chosen at its center. -/
def arcCoeff (L : LineCocycle E M ι) {W : Opens M} (s : L.sectionsOn W) (c : ℂ → M) :
    ℂ → ℂ :=
  L.openCoeff s (L.indexAt (c 0)) ∘ c

theorem contMDiffAt_arcCoeff {W : Opens M} (s : L.sectionsOn W) (h0 : c 0 ∈ W)
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (L.arcCoeff s c) 0 := by
  exact (L.contMDiffAt_openCoeff s h0 (L.mem_domain (c 0))).comp 0 hc

theorem arcCoeff_restrict {W W' : Opens M} (i : W' ≤ W) (s : L.sectionsOn W)
    (h0 : c 0 ∈ W') (hc : ContinuousAt c 0) :
    L.arcCoeff (L.restrictSections i s) c =ᶠ[𝓝 0] L.arcCoeff s c := by
  have hn := hc.tendsto.eventually (W'.isOpen.mem_nhds h0)
  filter_upwards [hn] with z hz
  have hzW : c z ∈ W := i hz
  change L.openCoeff (L.restrictSections i s) (L.indexAt (c 0)) (c z) =
    L.openCoeff s (L.indexAt (c 0)) (c z)
  rw [L.openCoeff_apply _ _ ⟨c z, hz⟩, L.openCoeff_apply _ _ ⟨c z, hzW⟩]
  rfl

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B]

theorem exists_finite_order_arc (ho : IsOpenMap p) (hcl : IsClosedMap p) (hb : b ∈ U)
    (s : L.sectionsOn (fiberTube hp.continuous U))
    (hs : ∀ V : Opens B, ∀ j : V ≤ U, b ∈ V →
      L.restrictSections (fiberTube_mono hp.continuous j) s ≠ 0) :
    ∃ c : ℂ → M, p (c 0) = b ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0 ∧
      Filter.map (p ∘ c) (𝓝[≠] 0) = 𝓝[≠] b ∧ curveOrderAt (L.arcCoeff s c) 0 ≠ ⊤ := by
  obtain ⟨x, hx, hne⟩ := L.exists_nonzero_germ_on_fiber hp.continuous hcl hb s hs
  have hxU : x ∈ fiberTube hp.continuous U := by
    change p x ∈ U
    simpa [hx] using hb
  have hcoeff : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.openCoeff s (L.indexAt x)) x :=
    L.contMDiffAt_openCoeff s hxU (L.mem_domain x)
  have hparam : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (curveParameter b ∘ p) x :=
    (contMDiffAt_curveParameter b).comp_of_eq (hp x) hx
  have hpne : ¬ (curveParameter b ∘ p) =ᶠ[𝓝 x] 0 :=
    curveParameter_comp_ne_zero hp.continuous ho hx
  obtain ⟨c, hc0, hc, hcoeffne, hparamne⟩ := exists_detecting_arc hcoeff hparam hne hpne
  have hpc : (p ∘ c) 0 = b := by simpa [Function.comp_def, hc0] using hx
  have hpcsmooth : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ c) 0 := (hp (c 0)).comp 0 hc
  have hmap : Filter.map (p ∘ c) (𝓝[≠] 0) = 𝓝[≠] b :=
    map_nhdsNE_of_curveParameter hpcsmooth hpc (by simpa [Function.comp_def] using hparamne)
  refine ⟨c, hpc, hc, hmap, ?_⟩
  intro htop
  apply hcoeffne
  have hh := curveOrderAt_eq_top.mp htop
  change ∀ᶠ z in 𝓝 0, (L.openCoeff s (L.indexAt x) ∘ c) z = 0
  simpa only [arcCoeff, hc0] using hh

end ComplexGeometry.LineCocycle
