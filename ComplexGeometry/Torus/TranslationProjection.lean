module

public import ComplexGeometry.Torus.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import ComplexGeometry.Manifold.Canonical.Ring.Torsion
public import ComplexGeometry.Manifold.Canonical.Section.PowerDescent

/-!
# Projection to a translation quotient

The local expression of the projection is a translation, even when the chosen
chart uses a different lift. On a compact torus every pluricanonical form pulls
back to a constant coefficient on the universal cover.
-/

@[expose] public noncomputable section

open Function Set Module TauCeti
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

/-- The quotient projection by translations in a discrete subgroup. -/
abbrev translationProjection : E → AddAction.orbitRel.Quotient L E :=
  Quotient.mk (AddAction.orbitRel L E)

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [DiscreteTopology L] in
theorem translationProjection_eq_iff {x y : E} :
    translationProjection L x = translationProjection L y ↔ x - y ∈ L := by
  constructor
  · intro he
    obtain ⟨g, hg⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp (Quotient.exact he))
    rw [show x - y = g.val from sub_eq_iff_eq_add.mpr hg.symm]
    exact g.property
  · intro h
    exact Quotient.sound (AddAction.orbitRel_apply.mpr
      (AddAction.mem_orbit_iff.mpr ⟨⟨x - y, h⟩, sub_add_cancel _ _⟩))

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [DiscreteTopology L] in
theorem periodic_translationProjection {v : E} (hv : v ∈ L) :
    Periodic (translationProjection L) v :=
  fun x ↦ (translationProjection_eq_iff L).mpr (by simpa using hv)

theorem isCoveringMap_translationProjection : IsCoveringMap (translationProjection L) :=
  (isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd
    (G := L) (E := E)).isCoveringMap

theorem isLocalDiffeomorph_translationProjection :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (translationProjection L) :=
  isLocalDiffeomorph_addQuotientMk

theorem mapJacobian_translationProjection (x : E) :
    mapJacobian E (translationProjection L) x (translationProjection L x) x = 1 := by
  let q := translationProjection L
  let p := q x
  let P := chartAt E p
  have hp : p ∈ P.source := mem_chart_source E p
  have hs : q (P p) = q x := addQuotientMk_apply_of_mem_atlas_addQuotient
    (chart_mem_atlas E p) hp
  let b := P p - x
  have hbx : b + x ∈ P.target := by
    simpa only [b, sub_add_cancel] using P.map_source hp
  have ht : ContinuousAt (fun y : E ↦ b + y) x := continuousAt_const.add continuousAt_id
  have he : P ∘ q =ᶠ[𝓝 x] fun y ↦ b + y := by
    filter_upwards [(isCoveringMap_translationProjection L).continuous.continuousAt.preimage_mem_nhds
      (P.open_source.mem_nhds hp), ht.preimage_mem_nhds (P.open_target.mem_nhds hbx)] with y hy hb
    apply P.symm.injOn (P.map_source hy) hb
    change P.symm (P (q y)) = P.symm (b + y)
    rw [P.left_inv hy, chartAt_addQuotient_symm_eq_addQuotientMk p hb]
    exact (periodic_translationProjection L ((translationProjection_eq_iff L).mp hs) y).symm.trans
      (congrArg q (add_comm y b))
  change jacobian (P ∘ q) x = 1
  have hd : fderiv ℂ (fun y ↦ b + y) x = ContinuousLinearMap.id ℂ E :=
    ((hasFDerivAt_id (𝕜 := ℂ) x).const_add b).fderiv
  rw [jacobian, he.fderiv_eq, hd]
  exact LinearMap.det_id

theorem powerPullback_translationProjection_const [IsZLattice ℝ L]
    {m : ℤ} {w : AddAction.orbitRel.Quotient L E → ℂ}
    (hw : w ∈ canonicalPower E (AddAction.orbitRel.Quotient L E) m) :
    ∃ c : ℂ, powerPullback E (translationProjection L) m w = Function.const E c := by
  have := compactSpace_complexTorus L
  have h1 : (1 : AddAction.orbitRel.Quotient L E → ℂ) ∈
      canonicalPower E (AddAction.orbitRel.Quotient L E) m := by
    intro p
    apply (contMDiffOn_const (c := (1 : ℂ))).congr
    intro y hy
    simp [powerCoeff, transition_translationQuotient L (mem_chart_source E y) hy]
  obtain ⟨c, hc⟩ := proportional_to_frame hw h1 (fun _ ↦ one_ne_zero)
  refine ⟨c, ?_⟩
  funext x
  simp [powerPullback, mapJacobian_translationProjection, ← hc]

end ComplexGeometry
