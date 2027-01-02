module

public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import ComplexGeometry.Manifold.Canonical.Ring.Torsion

/-!
# Canonical powers of complex tori

In the quotient atlas for a discrete group of translations every transition is
locally a translation. The constant coefficient one therefore defines a frame.
For a full lattice, compactness makes the frame span the section space.
-/

public section

open Function Set Module TauCeti
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] (L : Submodule ℤ E) [DiscreteTopology L]

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

/-- The change of coordinates on the quotient has derivative the identity. -/
theorem translationQuotient_coordChange
    {p q x : AddAction.orbitRel.Quotient L E} (hp : x ∈ (chartAt E p).source)
    (hq : x ∈ (chartAt E q).source) :
    tangentCoordChange 𝓘(ℂ, E) q p x = ContinuousLinearMap.id ℂ E := by
  let P := chartAt E p
  let Q := chartAt E q
  let π := Quotient.mk (AddAction.orbitRel L E)
  have he : π (P x) = π (Q x) :=
    (addQuotientMk_apply_of_mem_atlas_addQuotient (chart_mem_atlas E p) hp).trans
      (addQuotientMk_apply_of_mem_atlas_addQuotient (chart_mem_atlas E q) hq).symm
  obtain ⟨g, hg⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp (Quotient.exact he))
  change (g : E) + Q x = P x at hg
  have hpt : (g : E) + Q x ∈ P.target := hg.symm ▸ P.map_source hp
  have hps : Q.symm (Q x) ∈ P.source := by rw [Q.left_inv hq]; exact hp
  have ha : ContinuousAt (fun y : E ↦ (g : E) + y) (Q x) :=
    continuousAt_const.add continuousAt_id
  have hloc : P ∘ Q.symm =ᶠ[𝓝 (Q x)] fun y ↦ (g : E) + y := by
    filter_upwards [Q.open_target.mem_nhds (Q.map_source hq),
      (Q.continuousAt_symm (Q.map_source hq)).preimage_mem_nhds (P.open_source.mem_nhds hps),
      ha.preimage_mem_nhds (P.open_target.mem_nhds hpt)] with y hy hp' hg'
    apply P.symm.injOn (P.map_source hp') hg'
    change P.symm (P (Q.symm y)) = P.symm ((g : E) + y)
    rw [P.left_inv hp', chartAt_addQuotient_symm_eq_addQuotientMk q hy,
      chartAt_addQuotient_symm_eq_addQuotientMk p hg']
    exact (Quotient.sound (AddAction.orbitRel_apply.mpr
      (AddAction.mem_orbit_iff.mpr ⟨g, rfl⟩))).symm
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  change fderiv ℂ (P ∘ Q.symm) (Q x) = _
  rw [hloc.fderiv_eq]
  exact ((hasFDerivAt_id (𝕜 := ℂ) (Q x)).const_add (g : E)).fderiv

theorem transition_translationQuotient {p q x : AddAction.orbitRel.Quotient L E}
    (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source) :
    transition E p q x = 1 := by
  rw [transition, translationQuotient_coordChange L hp hq]
  exact LinearMap.det_id

theorem mem_trivialDegrees_translationQuotient (m : ℤ) :
    m ∈ trivialDegrees E (AddAction.orbitRel.Quotient L E) := by
  refine mem_trivialDegrees_iff.mpr ⟨fun _ ↦ 1, ?_, fun _ ↦ one_ne_zero⟩
  apply mem_canonicalPower_iff.mpr
  intro p
  apply (contMDiffOn_const (c := (1 : ℂ))).congr
  intro x hx
  simp [powerCoeff, transition_translationQuotient L (mem_chart_source E x) hx]

/-- The canonical bundle is trivial even when the lattice has deficient rank. -/
theorem canonicalOrder_translationQuotient :
    canonicalOrder E (AddAction.orbitRel.Quotient L E) = 1 :=
  (canonicalOrder_eq_one_iff _ _).mpr (mem_trivialDegrees_translationQuotient L 1)

/-- Compactness of the translation quotient for a full lattice. -/
theorem compactSpace_complexTorus [IsZLattice ℝ L] :
    CompactSpace (AddAction.orbitRel.Quotient L E) := by
  have := FiniteDimensional.trans ℝ ℂ E
  apply isCompact_univ_iff.mp
  rw [← range_eq_univ.mpr (Quotient.mk_surjective (s := AddAction.orbitRel L E))]
  apply IsZLattice.isCompact_range_of_periodic L _ continuous_quotient_mk'
  intro z w hw
  apply Quotient.sound
  change (AddAction.orbitRel L E) (z + w) z
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  exact ⟨⟨w, hw⟩, add_comm w z⟩

/-- Each integral power on a complex torus has exactly one independent section. -/
theorem finrank_canonicalPower_complexTorus [IsZLattice ℝ L] (m : ℤ) :
    finrank ℂ (canonicalPower E (AddAction.orbitRel.Quotient L E) m) = 1 := by
  have := compactSpace_complexTorus L
  exact finrank_canonicalPower_of_frame (mem_trivialDegrees_translationQuotient L m)

theorem kodairaDimension_complexTorus [IsZLattice ℝ L] :
    kodairaDimension E (AddAction.orbitRel.Quotient L E) = 0 := by
  have := compactSpace_complexTorus L
  exact kodairaDimension_eq_zero_of_torsion E _ Nat.one_pos
    (mem_trivialDegrees_translationQuotient L _)

theorem firstPluricanonicalDegree_complexTorus [IsZLattice ℝ L] :
    firstPluricanonicalDegree E (AddAction.orbitRel.Quotient L E) = 1 := by
  have := compactSpace_complexTorus L
  exact (firstPluricanonicalDegree_eq_order_of_torsion E _ Nat.one_pos
    (mem_trivialDegrees_translationQuotient L _)).trans (canonicalOrder_translationQuotient L)

end ComplexGeometry
