module

public import ComplexGeometry.Manifold.Canonical.Cover.Root
public import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
public import ComplexGeometry.Manifold.Canonical.Ring.Order
import ComplexGeometry.Manifold.Extension.RootRegularity
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
public import Mathlib.Topology.Covering.Basic

/-!
# The unramified canonical cover

The cover of roots inherits its complex atlas from the base. In these coordinates
the Jacobian of the projection is one. The tautological section of the pulled-back
canonical bundle is therefore a holomorphic volume form on the cover.
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

namespace CanonicalRoot

instance instChartedSpace : ChartedSpace E (CanonicalRoot s hn hs) :=
  liftAtlas E isLocalHomeomorph_base

instance instIsManifold : IsManifold 𝓘(ℂ, E) ∞ (CanonicalRoot s hn hs) :=
  isManifold_liftAtlas isLocalHomeomorph_base

theorem isLocalDiffeomorph_base :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (base (s := s) (hn := hn) (hs := hs)) :=
  isLocalDiffeomorph_liftAtlas isLocalHomeomorph_base

theorem isCoveringMap_base [T2Space M] :
    IsCoveringMap (base (s := s) (hn := hn) (hs := hs)) :=
  isCoveringMap_of_constant_card isLocalHomeomorph_base hn card_fiber

instance instCompactSpace [T2Space M] [CompactSpace M] : CompactSpace (CanonicalRoot s hn hs) :=
  compactSpace_of_constant_card isLocalHomeomorph_base hn card_fiber

instance instNonempty [Nonempty M] : Nonempty (CanonicalRoot s hn hs) :=
  let ⟨r, _⟩ := surjective_base (hn := hn) (hs := hs) (Classical.arbitrary M)
  ⟨r⟩

theorem base_mem_source {p r : CanonicalRoot s hn hs} (hr : r ∈ (chartAt E p).source) :
    r.base ∈ (chartAt E p.base).source := by
  let h := isLocalHomeomorph_base (s := s) (hn := hn) (hs := hs)
  change r ∈ ((h.localInverseAt p).symm.trans (chartAt E p.base)).source at hr
  simpa using hr.2

theorem mapJacobian_base {p r : CanonicalRoot s hn hs} (hr : r ∈ (chartAt E p).source) :
    mapJacobian E base p p.base r = 1 := by
  have hc : (chartAt E p : CanonicalRoot s hn hs → E) = chartAt E p.base ∘ base :=
    chartAt_liftAtlas E isLocalHomeomorph_base p
  have he : chartAt E p.base ∘ base ∘ (chartAt E p).symm =ᶠ[𝓝 (chartAt E p r)] id := by
    filter_upwards [(chartAt E p).open_target.mem_nhds ((chartAt E p).map_source hr)] with y hy
    exact (congrFun hc ((chartAt E p).symm y)).symm.trans ((chartAt E p).right_inv hy)
  unfold mapJacobian
  rw [← jacobian_id (chartAt E p r)]
  unfold jacobian
  rw [he.fderiv_eq]

theorem powerPullback_base (m : ℤ) (g : M → ℂ) (r : CanonicalRoot s hn hs) :
    powerPullback E base m g r = g r.base := by
  simp only [powerPullback, mapJacobian_base (mem_chart_source E r), one_zpow, one_mul]

theorem powerCoeff_value {p r : CanonicalRoot s hn hs} (hr : r ∈ (chartAt E p).source) :
    powerCoeff E 1 value p r = coord p.base r := by
  have h := powerCoeff_powerPullback (isLocalDiffeomorph_base r).contMDiffAt hr
    (base_mem_source hr) 1 (fun _ ↦ r.value)
  simpa only [powerCoeff, coord, powerPullback_base, mapJacobian_base hr, zpow_one, one_mul] using h

theorem contMDiffAt_coord {r : CanonicalRoot s hn hs} {p : M}
    (hp : r.base ∈ (chartAt E p).source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (coord p) r := by
  apply contMDiffAt_of_pow hn (continuousAt_coord hp) (coord_ne_zero _ _ hp)
  simp_rw [coord_pow]
  exact ((s.property p).contMDiffAt ((chartAt E p).open_source.mem_nhds hp)).comp r
    (isLocalDiffeomorph_base r).contMDiffAt

/-- The tautological volume form in the atlas pulled back from the base. -/
def volume : canonicalPower E (CanonicalRoot s hn hs) 1 :=
  ⟨value, fun p ↦ ContMDiffOn.congr
    (f := coord p.base) (fun _ hr ↦
      (contMDiffAt_coord (base_mem_source hr)).contMDiffWithinAt)
        (fun _ hr ↦ powerCoeff_value hr)⟩

theorem volume_pow (r : CanonicalRoot s hn hs) :
    volume.val r ^ n = powerPullback E base n s.val r :=
  r.equation.trans (powerPullback_base _ _ _).symm

theorem canonicalOrder_eq_one : canonicalOrder E (CanonicalRoot s hn hs) = 1 :=
  (canonicalOrder_eq_one_iff E _).mpr
    (mem_trivialDegrees_iff.mpr ⟨value, volume.property, value_ne_zero⟩)

end CanonicalRoot
end ComplexGeometry
