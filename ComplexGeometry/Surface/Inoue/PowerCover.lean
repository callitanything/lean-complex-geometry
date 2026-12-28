module

public import ComplexGeometry.Algebra.Lattice.Shear.ShearPower
public import ComplexGeometry.Surface.Inoue.TypeM.Power
public import ComplexGeometry.Surface.Inoue.Basic
public import ComplexGeometry.Surface.Inoue.Upper.Period.PowerCover

/-!
# Cyclic covers within the three families of Inoue surfaces

The projection is induced by the identity of the universal cover.
For a negative determinant, every even power gives a positive presentation.
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y]
  [ChartedSpace E Y] {p : InouePlane → Y} (n : ℕ) (hn : 0 < n)

theorem InoueMatrix.exists_power_cover (d : InoueMatrix)
    (hp : IsQuotientCoveringMap p (Subgroup.closure d.generators))
    (hd : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ p) :
    ∃ π : (d.power n hn).data.Surface → Y, π ∘ (d.power n hn).data.proj = p ∧
      IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ π ∧
      IsQuotientCoveringMap π (deck π) ∧ (∀ y, Nat.card {z // π z = y} = n) ∧
      Nonempty (deck π ≃* Multiplicative (ZMod n)) := by
  rw [← d.group_eq] at hp
  obtain ⟨π, he, hπ, hc, hcard, f, _⟩ := d.data.extension.exists_power_cover
    (d.power n hn).data.extension hp hd hn (d.power_level n hn) (d.power_step n hn)
  exact ⟨π, he, hπ, hc, hcard, ⟨f⟩⟩

theorem InoueNMatrix.exists_power_cover (d : InoueNMatrix)
    (hp : IsQuotientCoveringMap p (Subgroup.closure d.generators))
    (hd : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ p) :
    ∃ π : (d.power n hn).Surface → Y, π ∘ (d.power n hn).proj = p ∧
      IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ π ∧
      IsQuotientCoveringMap π (deck π) ∧ (∀ y, Nat.card {z // π z = y} = n) ∧
      Nonempty (deck π ≃* Multiplicative (ZMod n)) := by
  rw [← d.group_eq] at hp
  have hl : (d.power n hn).extension.level = d.extension.level :=
    congrArg ShearLattice.group (d.power_lattice n hn)
  obtain ⟨π, he, hπ, hc, hcard, f, _⟩ := d.extension.exists_power_cover
    (d.power n hn).extension hp hd hn hl (d.power_step n hn)
  exact ⟨π, he, hπ, hc, hcard, ⟨f⟩⟩

include hn in
theorem IsInoueSurface.exists_cyclic_cover (h : IsInoueSurface E Y) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (ℂ × ℂ) X) (π : X → Y),
      IsInoueSurface (ℂ × ℂ) X ∧ IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ π ∧
      IsQuotientCoveringMap π (deck π) ∧ (∀ y, Nat.card {z // π z = y} = n) ∧
      Nonempty (deck π ≃* Multiplicative (ZMod n)) := by
  obtain ⟨_, H, p, hg, hp, hd⟩ := h
  cases hg with
  | translation d =>
    obtain ⟨π, _, he⟩ := d.exists_power_cover n hn hp hd
    exact ⟨_, _, _, π, (d.power n hn).isInoueSurface, he⟩
  | shear d =>
    obtain ⟨π, _, he⟩ := d.exists_power_cover n hn hp hd
    exact ⟨_, _, _, π, (d.power n hn).isInoueSurface, he⟩

/-- The unramified double cover in the negative family, with square matrix
and unchanged level group. -/
theorem InoueNMatrix.exists_positive_double_cover (d : InoueNMatrix) (hm : d.N.det = -1) :
    ∃ (e : InoueNMatrix) (π : e.Surface → d.Surface),
      e.N = d.N ^ 2 ∧ e.N.det = 1 ∧ e.t = 0 ∧ e.lattice = d.lattice ∧
      e.step = d.step ^ 2 ∧ π ∘ e.proj = d.proj ∧
      IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ π ∧
      IsQuotientCoveringMap π (deck π) ∧ (∀ y, Nat.card {z // π z = y} = 2) ∧
      Nonempty (deck π ≃* Multiplicative (ZMod 2)) := by
  obtain ⟨π, he⟩ := d.exists_power_cover 2 (by decide) d.quotient
    (isLocalDiffeomorph_orbitProjection d.extension.group)
  refine ⟨d.power 2 (by decide), π, rfl, ?_, d.step_pow_t _ (d.minus hm),
    d.power_lattice _ _, d.power_step _ _, he⟩
  change (d.N ^ 2).det = _
  rw [Matrix.det_pow, hm]
  norm_num

end ComplexGeometry
