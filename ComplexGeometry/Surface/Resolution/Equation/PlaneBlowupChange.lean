module

public import ComplexGeometry.Surface.Resolution.Multiplicity.PlaneSlope
import ComplexGeometry.Analysis.PlaneCurve.VerticalTransform
import ComplexGeometry.Surface.Resolution.Equation.PlaneInverse

/-!
# A local change of coordinates lifts through the point blow-up
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PointBlowup

variable {f g : ℂ × ℂ → ℂ × ℂ} {c d : Bool} {z : ℂ}

private theorem eventually_eq_plane (hf : AnalyticAt ℂ f (0,z))
    (hg : AnalyticAt ℂ g (0,z))
    (he : ∀ᶠ p in 𝓝 ((0,z) : ℂ × ℂ), p.1 ≠ 0 → f p = g p) :
    f =ᶠ[𝓝 (0,z)] g := by
  have h₁ := eventually_eq_of_eq_off_fst (analyticAt_fst.comp hf) (analyticAt_fst.comp hg)
    (he.mono fun _ h hn ↦ congrArg Prod.fst (h hn))
  have h₂ := eventually_eq_of_eq_off_fst (analyticAt_snd.comp hf) (analyticAt_snd.comp hg)
    (he.mono fun _ h hn ↦ congrArg Prod.snd (h hn))
  exact (h₁.and h₂).mono fun _ h ↦ Prod.ext h.1 h.2

theorem eventually_model_liftedCoordinate (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hd : axis d (liftedDirection f c (0,z)) ≠ 0) :
    ∀ᶠ p in 𝓝 ((0,z) : ℂ × ℂ), model d (liftedCoordinate f c d p) = f (model c p) := by
  have hh := (analyticAt_axis d _).comp (analyticAt_liftedDirection hf c z)
  exact (hh.continuousAt.eventually_ne hd).mono fun _ h ↦ model_liftedCoordinate h0 h

theorem isLocalDiffeomorphAt_liftedCoordinate
    (h : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ f 0)
    (h0 : f 0 = 0) (hd : axis d (liftedDirection f c (0,z)) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (liftedCoordinate f c d) (0,z) := by
  let g : ℂ × ℂ → ℂ × ℂ := h.localInverse
  have he : g ∘ f =ᶠ[𝓝 0] id := h.localInverse_eventuallyEq_left
  have hf := analyticAt_plane h.contMDiffAt
  have hg : AnalyticAt ℂ g 0 := by
    have hg' : AnalyticAt ℂ g (f 0) := analyticAt_plane h.contMDiffAt_localInverse
    rwa [h0] at hg'
  have hg0 : g 0 = 0 := by simpa [h0] using he.eq_of_nhds
  have hc := axis_liftedDirection_inverse hf hg h0 he hd
  have ha := analyticAt_liftedCoordinate hf hd
  have hb : AnalyticAt ℂ (liftedCoordinate g d c) (liftedCoordinate f c d (0,z)) := by
    rw [liftedCoordinate_zero]
    exact analyticAt_liftedCoordinate hg hc
  apply isLocalDiffeomorphAt_plane_of_leftInverse ha hb
  apply eventually_eq_plane (hb.comp ha) analyticAt_id
  have ht := ha.continuousAt.tendsto
  rw [liftedCoordinate_zero] at ht
  have hm := (analyticAt_model c (0,z)).continuousAt.tendsto
  rw [(model_eq_zero c _).mpr rfl] at hm
  filter_upwards [eventually_model_liftedCoordinate hf h0 hd,
    ht.eventually (eventually_model_liftedCoordinate hg hg0 hc),hm.eventually he]
    with p hp hq hi hn
  apply eq_of_model_eq (c := c) hn
  change model c (liftedCoordinate g d c (liftedCoordinate f c d p)) = model c p
  rw [hq,hp]
  exact hi

/-- At a finite slope for the old chart one obtains either a finite
slope for the new chart or the vertical direction in its other chart. -/
theorem exists_liftedCoordinate
    (h : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ f 0)
    (h0 : f 0 = 0) (c : Bool) (z : ℂ) :
    ∃ (d : Bool) (b : ℂ) (H : ℂ × ℂ → ℂ × ℂ), (d = true → b = 0) ∧
      H (0,z) = (0,b) ∧
      IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ H (0,z) ∧
      ∀ᶠ p in 𝓝 (0,z), model d (H p) = f (model c p) := by
  have hex : ∃ d : Bool, axis d (liftedDirection f c (0,z)) ≠ 0 ∧
      (d = true → chartSlope d (liftedDirection f c (0,z)) = 0) := by
    by_cases hn : (liftedDirection f c (0,z)).1 = 0
    · exact ⟨true,fun he ↦ liftedDirection_ne_zero h c z (Prod.ext hn he),
        fun _ ↦ by simp [chartSlope,axis,hn]⟩
    · exact ⟨false,hn,by simp⟩
  obtain ⟨d,hd,hv⟩ := hex
  exact ⟨d,_,_,hv,liftedCoordinate_zero f c d z,isLocalDiffeomorphAt_liftedCoordinate h h0 hd,
    eventually_model_liftedCoordinate (analyticAt_plane h.contMDiffAt) h0 hd⟩

end PointBlowup

end ComplexGeometry
