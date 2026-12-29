module

public import ComplexGeometry.Manifold.FibreBundle.BundleChart

/-!
# Joint holomorphicity and fibre maps of changes of trivialization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicBundleChart

variable {E D W M B F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace D B]
  [TopologicalSpace F] [ChartedSpace W F] {p : M → B} {U V : Set B}
variable (s : HolomorphicBundleChart E D W F p U) (t : HolomorphicBundleChart E D W F p V)

/-- The fibre coordinate in $t$ of a point written in $s$.
The assertions about this function are restricted to the overlap. -/
def change (b : B) (z : F) : F := (t.chart (s.coord b z)).2

theorem chart_coord {b : B} (hb : b ∈ U ∩ V) (z : F) :
    t.chart (s.coord b z) = (b,s.change t b z) := by
  have hs := s.coord_proj hb.1 z
  exact Prod.ext ((t.fst _ (t.mem_source (hs.symm ▸ hb.2))).trans hs) rfl

theorem coord_change {b : B} (hb : b ∈ U ∩ V) (z : F) :
    t.coord b (s.change t b z) = s.coord b z := by
  have hs := s.coord_proj hb.1 z
  change t.chart.symm (b,s.change t b z) = _
  rw [← s.chart_coord t hb z]
  exact t.chart.left_inv (t.mem_source (hs.symm ▸ hb.2))

theorem contMDiffOn_change :
    ContMDiffOn (𝓘(ℂ,D).prod 𝓘(ℂ,W)) 𝓘(ℂ,W) ∞ (uncurry (s.change t))
      ((U ∩ V) ×ˢ univ) := by
  intro x hx
  have hs := s.chart.contMDiffOn_invFun.contMDiffAt
    (s.chart.open_target.mem_nhds (s.mem_target hx.1.1 x.2))
  have hm := t.mem_source (show p (s.coord x.1 x.2) ∈ V from
    (s.coord_proj hx.1.1 x.2).symm ▸ hx.1.2)
  have ht := t.chart.contMDiffOn_toFun.contMDiffAt (t.chart.open_source.mem_nhds hm)
  exact (ht.comp x hs).snd.contMDiffWithinAt

theorem change_self {b : B} (hb : b ∈ U) (z : F) :
    s.change s b z = z := congrArg Prod.snd (s.chart.right_inv (s.mem_target hb z))

theorem change_change {T : Set B} (u : HolomorphicBundleChart E D W F p T)
    {b : B} (hb : b ∈ U ∩ V ∩ T) (z : F) :
    t.change u b (s.change t b z) = s.change u b z := by
  exact congrArg (fun y ↦ (u.chart y).2) (s.coord_change t hb.1 z)

theorem exists_change_equiv {b : B} (hb : b ∈ U ∩ V) :
    ∃ e : F ≃ₘ⟮𝓘(ℂ,W),𝓘(ℂ,W)⟯ F, s.change t b = e := by
  obtain ⟨e,he⟩ := (s.coordinate hb.1).exists_change (t.coordinate hb.2)
  refine ⟨e,funext fun z ↦ (t.coordinate hb.2).injective ?_⟩
  exact (s.coord_change t hb z).trans (congrFun he z)

end ComplexGeometry.HolomorphicBundleChart
