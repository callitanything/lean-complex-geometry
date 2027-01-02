module

public import ComplexGeometry.Algebra.Lattice.Shear.ShearGroup
import ComplexGeometry.Topology.Lattice.LatticeCoordinates
import ComplexGeometry.Topology.Covering.Deck.CoverTower
import ComplexGeometry.Manifold.Canonical.Descent.StandardVolume
import ComplexGeometry.Surface.Kodaira.Primary.PrimaryCriterion
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
public import ComplexGeometry.Manifold.Quotient.FreeQuotient
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Algebra.Lattice.Complex.ProductLattice
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Compact holomorphic quotients by shear groups

A nonsymmetric cross term makes the quotient a primary Kodaira surface.
-/

@[expose] public noncomputable section

open Function Set Module
open scoped Manifold ContDiff

namespace ComplexGeometry.ShearPeriods

variable (d : ShearPeriods)

instance instProperlyDiscontinuousSMulShift : ProperlyDiscontinuousSMul d.Shift (ℂ × ℂ) := by
  have := discrete_product_lattice d.base d.fiber
  let a : d.Shift → d.base.prod d.fiber :=
    fun g ↦ ⟨(g.u, g.v), g.u.property, g.v.property⟩
  let D : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ := fun p ↦
    (p.2.1 - p.1.1, p.2.2 - p.1.2 - d.slope (p.2.1 - p.1.1) * p.1.1)
  refine properlyDiscontinuousSMul_of_displacement _ a ?_ D (by fun_prop) ?_
  · intro g h he
    exact Shift.ext (Subtype.ext (congrArg Prod.fst (congrArg Subtype.val he)))
      (Subtype.ext (congrArg Prod.snd (congrArg Subtype.val he)))
  · intro g x
    simp [D, a, smul_apply]

abbrev Surface := MulAction.orbitRel.Quotient d.Shift (ℂ × ℂ)

abbrev proj : ℂ × ℂ → d.Surface := orbitProjection d.Shift

theorem quotient : IsQuotientCoveringMap d.proj d.Shift :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem localDiffeomorph : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ d.proj :=
  isLocalDiffeomorph_orbitProjection d.Shift

theorem proj_eq_iff (x y : ℂ × ℂ) :
    d.proj x = d.proj y ↔ x.1 - y.1 ∈ d.base ∧
      x.2 - y.2 - d.slope (x.1 - y.1) * y.1 ∈ d.fiber := by
  rw [eq_comm, proj, orbitProjection_eq_iff]
  constructor
  · rintro ⟨g, rfl⟩
    simpa only [smul_apply, add_sub_cancel_left] using And.intro g.u.property g.v.property
  · rintro ⟨hu, hv⟩
    refine ⟨⟨⟨_, hu⟩, ⟨_, hv⟩⟩, ?_⟩
    rw [smul_apply]
    apply Prod.ext <;> dsimp <;> ring

theorem compactSpace : CompactSpace d.Surface := by
  obtain ⟨K, hK, hK'⟩ := exists_compact_lattice_representatives d.base
  obtain ⟨L, hL, hL'⟩ := exists_compact_lattice_representatives d.fiber
  have he : d.proj '' (K ×ˢ L) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := d.quotient.surjective y
    obtain ⟨u, hu⟩ := hK' x.1
    obtain ⟨v, hv⟩ := hL' (x.2 + d.slope u * x.1)
    let g : d.Shift := ⟨u, v⟩
    exact ⟨g • x, ⟨hu, by simpa only [smul_apply, g, add_assoc] using hv⟩,
      orbitProjection_smul _ g x⟩
  exact isCompact_univ_iff.mp (he ▸ (hK.prod hL).image d.quotient.continuous)

theorem bundle : HasEllipticBundle (ℂ × ℂ) d.Surface := by
  apply hasEllipticBundle_of_periods d.base d.fiber d.localDiffeomorph d.quotient.surjective
  · exact fun x y he ↦ ((d.proj_eq_iff x y).mp he).1
  · intro u hu z
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w - d.slope u * z, ?_⟩
      symm
      apply (d.proj_eq_iff _ _).mpr
      simp [hu]
    · rintro ⟨w, rfl⟩
      refine ⟨w + d.slope u * z, ?_⟩
      apply (d.proj_eq_iff _ _).mpr
      simp [hu]
  · intro u z w
    simp [d.proj_eq_iff]

theorem volume : ∃ w : d.Surface → ℂ, w ∈ canonicalPower (ℂ × ℂ) d.Surface 1 ∧
    (∀ y, w y ≠ 0) ∧ powerPullback (ℂ × ℂ) d.proj 1 w = 1 :=
  exists_standard_volume d.localDiffeomorph d.quotient.surjective
    (fun g : d.Shift ↦ (g • ·)) shift_contDiff (fun g ↦ funext (orbitProjection_smul _ g))
    (fun _ _ ↦ (orbitProjection_eq_iff _).mp) shift_jacobian

theorem fundamentalGroup (y : d.Surface) : Nonempty (FundamentalGroup d.Surface y ≃* d.Shift) :=
  nonempty_fundamentalGroup_equiv_of_quotient d.quotient y

theorem primary (u v : d.base) (h : d.slope u * v ≠ d.slope v * u) :
    IsPrimaryKodairaSurface (ℂ × ℂ) d.Surface := by
  have hc : IsCompactComplexSurface (ℂ × ℂ) d.Surface :=
    ⟨inferInstance, inferInstance, d.compactSpace, inferInstance, by simp [finrank_prod]⟩
  apply (d.bundle.isPrimaryKodairaSurface_iff hc (d.proj 0)).mpr
  constructor
  · obtain ⟨w, hw, h₀, _⟩ := d.volume
    exact (canonicalOrder_eq_one_iff _ _).mpr (mem_trivialDegrees_iff.mpr ⟨w, hw, h₀⟩)
  · intro ha
    obtain ⟨e⟩ := d.fundamentalGroup (d.proj 0)
    apply not_commutative u v h
    exact ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

end ComplexGeometry.ShearPeriods
