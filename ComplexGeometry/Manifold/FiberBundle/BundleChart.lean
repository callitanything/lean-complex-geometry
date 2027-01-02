module

public import ComplexGeometry.Fibration.RegularFiber.FiberCoordinate
import ComplexGeometry.Topology.FiberBundle.LocalProduct.GlobalCoordinates
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberTransport

/-!
# Coordinates for the pullback of a holomorphic bundle to a vector space
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E D W F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace F] [ChartedSpace W F]
  {Y B : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
  [TopologicalSpace B] [ChartedSpace D B]

/-- One holomorphic trivialization over a whole open subset of the base. -/
structure HolomorphicBundleChart (f : Y → B) (U : Set B) where
  chart : PartialDiffeomorph 𝓘(ℂ, E) (𝓘(ℂ, D).prod 𝓘(ℂ, W)) Y (B × F) ∞
  isOpen : IsOpen U
  source : chart.source = f ⁻¹' U
  target : chart.target = U ×ˢ univ
  fst : ∀ y ∈ chart.source, (chart y).1 = f y

variable {E D W F} {f : Y → B} {U : Set B}

theorem IsHolomorphicFiberBundle.exists_chart (h : IsHolomorphicFiberBundle E D W F f) (b : B) :
    ∃ U : Set B, b ∈ U ∧ Nonempty (HolomorphicBundleChart E D W F f U) := by
  obtain ⟨U, ho, hb, e, hs, ht, hf⟩ := h.2.2 b
  exact ⟨U, hb, ⟨⟨e, ho, hs, ht, hf⟩⟩⟩

namespace HolomorphicBundleChart

variable (t : HolomorphicBundleChart E D W F f U) {b : B} {y : Y}

theorem mem_source (hy : f y ∈ U) : y ∈ t.chart.source := by
  rw [t.source]
  exact hy

theorem mem_target (hb : b ∈ U) (w : F) : (b, w) ∈ t.chart.target := by
  rw [t.target]
  exact ⟨hb, mem_univ _⟩

/-- Fiber coordinate supplied by the trivialization. -/
def coord (b : B) (w : F) := t.chart.symm (b, w)

theorem coord_proj (hb : b ∈ U) (w : F) : f (t.coord b w) = b := by
  have hm := t.mem_target hb w
  exact (t.fst _ (t.chart.map_target hm)).symm.trans
    (congrArg Prod.fst (t.chart.right_inv hm))

theorem coordinate (hb : b ∈ U) : IsHolomorphicFiberCoordinate E W f b (t.coord b) := by
  refine ⟨?_, t.coord_proj hb, fun y ↦ (t.chart y).2, ?_, ?_⟩
  · have hj : ContMDiff 𝓘(ℂ, W) (𝓘(ℂ, D).prod 𝓘(ℂ, W)) ∞ (fun z : F ↦ (b, z)) :=
      contMDiff_const.prodMk contMDiff_id
    exact fun z ↦ (t.chart.contMDiffOn_invFun.contMDiffAt
      (t.chart.open_target.mem_nhds (t.mem_target hb z))).comp z (hj z)
  · intro z
    exact congrArg Prod.snd (t.chart.right_inv (t.mem_target hb z))
  · intro y hy
    have hm := t.mem_source (show f y ∈ U by rw [hy]; exact hb)
    refine ⟨?_, (t.chart.contMDiffOn_toFun.contMDiffAt (t.chart.open_source.mem_nhds hm)).snd⟩
    rw [coord, ← hy, ← t.fst _ hm, Prod.mk.eta]
    exact t.chart.left_inv hm

/-- Transport without changing the fiber coordinate in this chart. -/
def transport : FiberTransport (F := F) (IsHolomorphicFiberCoordinate E W f) U where
  move c y := t.coord c (t.chart y).2
  stay b hb e he w := by
    have hm := t.mem_source (show f (e w) ∈ U by rw [he.2.1]; exact hb)
    rw [coord, ← he.2.1 w, ← t.fst _ hm, Prod.mk.eta]
    exact t.chart.left_inv hm
  continuousAt b hb c hc e he w := by
    have hm := t.mem_source (show f (e w) ∈ U by rw [he.2.1]; exact hb)
    let a : B × Y → B × F := fun p ↦ (p.1, (t.chart p.2).2)
    have ha : ContinuousAt a (c, e w) := by
      have hx := (t.chart.contMDiffOn_toFun.contMDiffAt
        (t.chart.open_source.mem_nhds hm)).continuousAt
      exact continuousAt_fst.prodMk (hx.comp_of_eq continuousAt_snd rfl).snd
    have ht := t.chart.contMDiffOn_invFun.contMDiffAt
      (t.chart.open_target.mem_nhds (t.mem_target hc (t.chart (e w)).2))
    exact ht.continuousAt.comp_of_eq ha rfl
  preserve b hb c hc e he := by
    obtain ⟨a, ha⟩ := he.exists_change (t.coordinate hb)
    have hu (w : F) : (t.chart (e w)).2 = a w := by
      rw [ha, comp_apply]
      exact congrArg Prod.snd (t.chart.right_inv (t.mem_target hb (a w)))
    change IsHolomorphicFiberCoordinate E W f c (fun w ↦ t.coord c (t.chart (e w)).2)
    simp only [hu]
    exact (t.coordinate hc).reparametrize a

end HolomorphicBundleChart

/-- A continuous family of holomorphic parametrizations over a vector space.
No regularity in the base beyond continuity is asserted. -/
theorem IsHolomorphicFiberBundle.exists_coordinates (h : IsHolomorphicFiberBundle E D W F f)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {q : V → B} (hq : Continuous q) :
    ∃ e : V → F → Y, Continuous (uncurry e) ∧
      ∀ x, IsHolomorphicFiberCoordinate E W f (q x) (e x) := by
  choose U hU ht using h.exists_chart
  let t := fun b ↦ Classical.choice (ht b)
  have he := (t (q 0)).coordinate (hU (q 0))
  exact exists_global_fiber_coordinates hq (fun b ↦ (t b).isOpen) (fun b ↦ ⟨b, hU b⟩)
    (fun b ↦ (t b).transport) he.1.continuous he

end ComplexGeometry
