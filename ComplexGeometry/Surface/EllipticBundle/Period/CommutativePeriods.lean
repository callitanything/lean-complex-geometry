module

import ComplexGeometry.Surface.EllipticBundle.Betti
import ComplexGeometry.Topology.Lattice.LatticeCocycle
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
public import ComplexGeometry.Topology.Betti.Basic

/-!
# Continuous product coordinates in the commutative case
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.EllipticCoordinates

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F]
  [IsZLattice ℝ B] [IsZLattice ℝ F] {f : Y → EllipticQuotient B}
  (t : EllipticCoordinates E B F f)

theorem exists_product_coordinates (hb : firstBettiNumber Y = 4) :
    ∃ b : ℂ → ℂ, Continuous b ∧ ∀ x y : ℂ × ℂ,
      t.proj (x.1, x.2 + b x.1) = t.proj (y.1, y.2 + b y.1) ↔
        x.1 - y.1 ∈ B ∧ x.2 - y.2 ∈ F := by
  classical
  have hchar : t.linearCharacter = 1 := by
    by_contra h
    have htwo := t.firstBettiNumber_of_nontrivial h
    rw [hb] at htwo
    norm_num at htwo
  have hcomm : commutator (deck t.proj) = ⊥ := by
    by_contra h
    have hthree := t.firstBettiNumber_of_trivial hchar
    rw [ite_eq_right h, hb] at hthree
    norm_num at hthree
  have hc : IsMulCommutative (deck t.proj) := (commutator_eq_bot_iff _).mp hcomm
  let : CommGroup (deck t.proj) := { (inferInstance : Group (deck t.proj)) with
    mul_comm := isMulCommutative_iff.mp hc }
  let : Module.Free ℤ B := ZLattice.module_free ℝ B
  let q : Additive (deck t.proj) →ₗ[ℤ] B := t.displacement.toAdditiveLeft.toIntLinearMap
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id t.displacement_surjective
  have hs' (u : B) : q (s u) = u := LinearMap.congr_fun hs u
  let g : B → deck t.proj := fun u ↦ Multiplicative.ofAdd (s u)
  have hgadd (u v : B) : g (u + v) = g u * g v := by
    change Multiplicative.ofAdd (s (u + v)) = Multiplicative.ofAdd (s u + s v)
    rw [map_add]
  have hgdisp (u : B) : (t.displacement (g u)).toAdd = u := hs' u
  have hslope (h : deck t.proj) : t.slope h 0 = 1 := by
    rw [← t.linearCharacter_apply, hchar]
    rfl
  let a : B → ℂ → ℂ := fun u z ↦ (g u • (z, (0 : ℂ))).2
  have ha (u : B) : Continuous (a u) := by
    exact ((continuous_const_smul (g u)).comp (continuous_id.prodMk continuous_const)).snd
  have hac (u v : B) (z : ℂ) : a (u + v) z = a u (z + v) + a v z := by
    change (g (u + v) • (z, (0 : ℂ))).2 = _
    rw [hgadd, mul_smul, t.snd_smul, hslope, one_mul, t.fst_smul, hgdisp]
    simp [a, add_comm]
  obtain ⟨b, hbcont, hbshift⟩ := exists_continuous_lattice_primitive B a ha hac
  refine ⟨b, hbcont, ?_⟩
  have hshift (u : B) (z w : ℂ) :
      t.proj (z + u, w + b (z + u)) = t.proj (z, w + b z) := by
    have heq : g u • (z, w + b z) = (z + u, w + b (z + u)) := by
      apply Prod.ext
      · rw [t.fst_smul, hgdisp]
        simp [add_comm]
      · rw [t.snd_smul, hslope, one_mul, hbshift]
        change w + b z + a u z = w + (b z + a u z)
        ring
    rw [← heq]
    exact deck.proj_smul (g u) _
  intro x y
  constructor
  · intro hxy
    have hx : x.1 - y.1 ∈ B := by
      apply (translationProjection_eq_iff B).mp
      have h := congrArg f hxy
      simpa only [t.base] using h
    let u : B := ⟨x.1 - y.1, hx⟩
    have hu : y.1 + (u : ℂ) = x.1 := add_sub_cancel _ _
    have heq := hshift u y.1 y.2
    rw [hu] at heq
    have hv := (t.vertical_eq_iff x.1 (x.2 + b x.1) (y.2 + b x.1)).mp (hxy.trans heq.symm)
    refine ⟨hx, ?_⟩
    simpa only [add_sub_add_right_eq_sub] using hv
  · rintro ⟨hx, hy⟩
    let u : B := ⟨x.1 - y.1, hx⟩
    have hu : y.1 + (u : ℂ) = x.1 := add_sub_cancel _ _
    have heq := hshift u y.1 y.2
    rw [hu] at heq
    have hv : x.2 + b x.1 - (y.2 + b x.1) ∈ F := by
      simpa only [add_sub_add_right_eq_sub] using hy
    exact ((t.vertical_eq_iff x.1 _ _).mpr hv).trans heq

end ComplexGeometry.EllipticCoordinates
