module

public import ComplexGeometry.Manifold.Submersion.SubmersionChart
public import ComplexGeometry.LineBundle.Basic

/-!
# Compact patches in submersion charts with a line frame

The same compact set in the first coordinate is used for every
parameter. The inverse coordinate map is required on that whole set.
Only its interior is used to cover the total space.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F M B κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B} {b c : B} {L : LineCocycle E M κ}

/-- A submersion chart, a line frame and a compact set in the
vertical model. The parameter chart is fixed by the center b. -/
structure FiberPatch (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : M → B) (b : B) (L : LineCocycle E M κ) where
  chart : SubmersionChart F E ℂ p b
  frame : κ
  K : Set F
  compact : IsCompact K

namespace FiberPatch

variable (Q : FiberPatch F p b L) {x : M} {z : F × ℂ}

def region : Set M := Q.chart.source ∩ ↑(L.domain Q.frame)

def domain : Set M := Q.region ∩ (Prod.fst ∘ Q.chart.coord) ⁻¹' interior Q.K

def target : Set (F × ℂ) := Q.chart.coord.target ∩ Q.chart.coord.invFun ⁻¹' Q.region

def Valid (t : ℂ) : Prop := ∀ w ∈ Q.K, (w, t) ∈ Q.target

theorem contMDiffAt_coord (hx : x ∈ Q.region) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F × ℂ) ∞ Q.chart.coord x :=
  Q.chart.coord.contMDiffOn_toFun.contMDiffAt
    (Q.chart.coord.open_source.mem_nhds (Q.chart.subset hx.1))

theorem contMDiffAt_inv (hz : z ∈ Q.target) :
    ContMDiffAt 𝓘(ℂ, F × ℂ) 𝓘(ℂ, E) ∞ Q.chart.coord.invFun z :=
  Q.chart.coord.contMDiffOn_invFun.contMDiffAt (Q.chart.coord.open_target.mem_nhds hz.1)

theorem open_region : IsOpen Q.region :=
  Q.chart.open_source.inter (L.domain Q.frame).isOpen

theorem open_domain : IsOpen Q.domain := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem (Q.open_region.mem_nhds hx.1)
    ((Q.contMDiffAt_coord hx.1).continuousAt.fst.preimage_mem_nhds
      (isOpen_interior.mem_nhds hx.2))

theorem open_target : IsOpen Q.target := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (Q.chart.coord.open_target.mem_nhds hz.1)
    ((Q.contMDiffAt_inv hz).continuousAt.preimage_mem_nhds (Q.open_region.mem_nhds hz.2))

theorem inv_coord (hx : x ∈ Q.region) : Q.chart.coord.invFun (Q.chart.coord x) = x :=
  Q.chart.coord.toOpenPartialHomeomorph.left_inv (Q.chart.subset hx.1)

theorem coord_inv (hz : z ∈ Q.target) : Q.chart.coord (Q.chart.coord.invFun z) = z :=
  Q.chart.coord.toOpenPartialHomeomorph.right_inv hz.1

theorem mem_target (hx : x ∈ Q.region) : Q.chart.coord x ∈ Q.target :=
  ⟨Q.chart.coord.toOpenPartialHomeomorph.map_source (Q.chart.subset hx.1),
    show Q.chart.coord.invFun (Q.chart.coord x) ∈ Q.region by rw [Q.inv_coord hx]; exact hx⟩

theorem inv_mem_domain (hz : z ∈ Q.target) (hw : z.1 ∈ interior Q.K) :
    Q.chart.coord.invFun z ∈ Q.domain := by
  refine ⟨hz.2, ?_⟩
  change (Q.chart.coord (Q.chart.coord.invFun z)).1 ∈ interior Q.K
  rw [Q.coord_inv hz]
  exact hw

theorem proj_inv (hz : z ∈ Q.target) : p (Q.chart.coord.invFun z) = (chartAt ℂ b).symm z.2 := by
  have h := Q.chart.proj (Q.chart.coord.invFun z) hz.2.1
  rw [Q.coord_inv hz] at h
  rw [h, (chartAt ℂ b).left_inv (Q.chart.map_source hz.2.1)]

theorem coord_eq (hx : x ∈ Q.region) (he : p x = c) :
    Q.chart.coord x = ((Q.chart.coord x).1, chartAt ℂ b c) := by
  exact Prod.ext rfl ((Q.chart.proj x hx.1).trans (congrArg (chartAt ℂ b) he))

theorem eventually_valid {t : ℂ} (h : Q.Valid t) : ∀ᶠ s in 𝓝 t, Q.Valid s := by
  obtain ⟨U, V, _, hV, hU, ht, hUV⟩ := generalized_tube_lemma Q.compact
    (isCompact_singleton (x := t)) Q.open_target (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      change y = t at hy
      subst y
      exact h x hx)
  filter_upwards [hV.mem_nhds (ht rfl)] with s hs w hw
  exact hUV ⟨hU hw, hs⟩

end FiberPatch
end ComplexGeometry.LineCocycle
