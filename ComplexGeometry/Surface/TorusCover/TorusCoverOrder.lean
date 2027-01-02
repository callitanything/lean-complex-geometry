module

public import ComplexGeometry.Torus.Lift
public import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Algebra.Affine.FixedPoint
import ComplexGeometry.Algebra.Lattice.Complex.LatticeTrace
import ComplexGeometry.Algebra.Lattice.Rotation.RootRealPart
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import ComplexGeometry.Manifold.Canonical.Cover.Components
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Covering.FiniteCover
public import ComplexGeometry.Torus.Basic
public import ComplexGeometry.Torus.TranslationProjection

/-!
# Canonical orders of complex surfaces covered by tori

A torus covering the surface also covers the connected canonical cover.
A primitive deck transformation there is fixed-point-free when the order
is greater than one. Its affine lift has determinant the corresponding
primitive root and trace one plus this determinant. The lattice forces the
real part of the latter to be rational.
-/

public section

open Function Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

variable [IsZLattice ℝ L] {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ, E) ∞ Y] [T2Space Y] [PreconnectedSpace Y]
  {π : AddAction.orbitRel.Quotient L E → Y}
  (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
  {a : Y → Y} (ha : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ a)

include hπ ha in
theorem rational_re_volume_multiplier_of_no_fixed_point (hE : finrank ℂ E = 2)
    (hfix : ∀ y, a y ≠ y) {w : Y → ℂ} (hw : w ∈ canonicalPower E Y 1)
    (h₀ : ∀ y, w y ≠ 0) {c : ℂ} (hc : powerPullback E a 1 w = c • w) :
    ∃ q : ℚ, (q : ℝ) = c.re := by
  obtain ⟨f, hf, he, hA, m, hm, hL⟩ := exists_affine_self_lift L hπ ha
  let A : E →ₗ[ℂ] E := (fderiv ℂ f 0).toLinearMap
  have hdet : LinearMap.det A = c := by
    have h := jacobian_pow_eq_of_translation_lift L hπ ha hw h₀ hc hf.contMDiff he 0
    rw [zpow_one] at h
    exact h
  have hfree (x : E) : A x + f 0 ≠ x := by
    intro h
    have hx : f x = x := (hA x).trans h
    exact hfix _ ((congrFun he x).symm.trans (congrArg (π ∘ translationProjection L) hx))
  have ht := trace_eq_one_add_det_of_no_fixed_point hE A (f 0) hfree
  obtain ⟨q, hq⟩ := trace_rat_of_lattice L A (fun v hv ↦ ⟨m, hm, hL _ hv⟩)
  refine ⟨q - 1, ?_⟩
  rw [Rat.cast_sub, Rat.cast_one, hq, ht, hdet, Complex.add_re, Complex.one_re]
  ring

include hπ in
theorem canonicalOrder_pos_of_torus_cover : 0 < canonicalOrder E Y := by
  have := compactSpace_complexTorus L
  apply Nat.pos_of_ne_zero
  rw [ne_eq, ← (canonicalOrder_eq_zero_iff_of_compact_localDiffeomorph hπ),
    canonicalOrder_translationQuotient]
  exact one_ne_zero

include hπ in
/-- The five possible orders for a surface with an unramified torus cover.
The order is one for a torus. The other values are the bi-elliptic entries
in Table 10 of Chapter VI of *Compact Complex Surfaces*. -/
theorem canonicalOrder_of_torus_surface_cover (hE : finrank ℂ E = 2) :
    canonicalOrder E Y = 1 ∨ canonicalOrder E Y = 2 ∨ canonicalOrder E Y = 3 ∨
      canonicalOrder E Y = 4 ∨ canonicalOrder E Y = 6 := by
  let n := canonicalOrder E Y
  have hn : 0 < n := canonicalOrder_pos_of_torus_cover L hπ
  by_cases h : n = 1
  · exact Or.inl h
  have hn' : 1 < n := by omega
  have := compactSpace_complexTorus L
  have hsurj := surjective_of_compact_localDiffeomorph hπ
  have : ConnectedSpace Y := hsurj.connectedSpace hπ.contMDiff.continuous
  have : CompactSpace Y := hsurj.compactSpace hπ.contMDiff.continuous
  obtain ⟨g, hg, hs⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y n).mpr (dvd_refl _))
  let s : canonicalPower E Y n := ⟨g, hg⟩
  let R := CanonicalRoot s hn hs
  let : ConnectedSpace R := CanonicalRoot.connectedSpace_of_order rfl
  obtain ⟨u, _, _, hu, _⟩ := CanonicalRoot.exists_cover_lift (s := s) (hs := hs) (hn := hn)
    rfl hπ (canonicalOrder_translationQuotient L)
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  let : NeZero n := ⟨hn.ne'⟩
  let ζ := hz.toRootsOfUnity
  have hprim : IsPrimitiveRoot (ζ.val : ℂ) n := hz
  have hfree (r : R) : ζ • r ≠ r := by
    intro hr
    have hone : ζ = 1 := CanonicalRoot.smul_injective r (hr.trans (one_smul _ _).symm)
    exact hprim.ne_one hn' (by rw [hone]; rfl)
  have hrat := rational_re_volume_multiplier_of_no_fixed_point L hu
    (CanonicalRoot.isLocalDiffeomorph_smul ζ) hE hfree
    CanonicalRoot.volume.property CanonicalRoot.value_ne_zero
    (CanonicalRoot.powerPullback_volume_smul ζ)
  exact order_of_primitive_root_rat_re hn hprim hrat

end ComplexGeometry
