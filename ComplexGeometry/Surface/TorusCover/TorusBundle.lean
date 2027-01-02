module

public import ComplexGeometry.Surface.EllipticBundle.Basic
public import ComplexGeometry.Surface.EllipticBundle.Period.DiagonalPeriods
public import ComplexGeometry.Torus.Coordinates
public import ComplexGeometry.Manifold.Canonical.Cover.Monodromy
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Surface.EllipticBundle.Diagonal.DiagonalAction
public import ComplexGeometry.Surface.TorusCover.TorusCoverOrder
public import ComplexGeometry.Torus.Basic
public import ComplexGeometry.Torus.Deck
public import ComplexGeometry.Torus.Lift

/-!
# The elliptic bundle of a nontorus surface covered by a torus

For a torus cover of a surface we pass to the connected canonical cover.
If the surface is not itself a torus, a generator acts with a nontrivial
volume multiplier. The horizontal and vertical periods in diagonal coordinates
then give a holomorphic bundle of elliptic curves over an elliptic curve.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]

omit [FiniteDimensional ℂ E] in
theorem DiagonalAction.hasEllipticBundle {n : ℕ} [NeZero n] [MulAction (rootsOfUnity n ℂ) X]
    {ζ : rootsOfUnity n ℂ} (hζ : IsPrimitiveRoot (ζ.val : ℂ) n) (hn : 1 < n)
    {q : X → Y} (hq : IsQuotientCoveringMap q (rootsOfUnity n ℂ))
    (hd : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ q)
    (L : Submodule ℤ (ℂ × ℂ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {π : ℂ × ℂ → X} (hp : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ π)
    (hs : Surjective π) (hπ : ∀ x y, π x = π y ↔ x - y ∈ L)
    {b : ℂ} (ha : ∀ z w, π (z + b, (ζ.val : ℂ) * w) = ζ • π (z, w)) :
    HasEllipticBundle E Y := by
  let B := horizontalPeriods (q ∘ π)
  have : DiscreteTopology B := discrete_first_periods L B (by omega : 0 < n)
    (horizontal_multiple_mem hπ ha hζ hq hn)
  have : IsZLattice ℝ B := full_first_periods L B (fst_mem hπ q)
  have : IsZLattice ℝ (verticalPeriods L) :=
    full_verticalPeriods L (hζ.ne_one hn) (rotation_preserves hπ ha)
  exact hasEllipticBundle_of_periods B (verticalPeriods L)
    (P := q ∘ π) (fun x ↦ (hp x).comp _ _ (hd _)) (hq.surjective.comp hs)
    (sub_mem_of_eq hπ ha hζ hq) (fun _ h ↦ h) (vertical_eq_iff hπ ha hζ hq)

variable [IsManifold 𝓘(ℂ, E) ∞ Y] [T2Space Y]

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

namespace CanonicalRoot

theorem hasEllipticBundle_of_torus {n : ℕ} {s : canonicalPower E Y n}
    {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0} (h : IsComplexTorus E (CanonicalRoot s hn hs))
    (hE : finrank ℂ E = 2) (hn' : 1 < n) : HasEllipticBundle E Y := by
  let : NeZero n := ⟨hn.ne'⟩
  let ζ := (Complex.isPrimitiveRoot_exp n hn.ne').toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.val : ℂ) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hfix (x : CanonicalRoot s hn hs) : ζ • x ≠ x := by
    intro he
    have hg : ζ = 1 := smul_injective x (he.trans (one_smul _ _).symm)
    exact hζ.ne_one hn' (by rw [hg]; rfl)
  obtain ⟨L, _, _, π, b, hp, ht, hπ, ha⟩ := h.exists_diagonal_coordinates hE
    (isLocalDiffeomorph_smul ζ) hfix volume.property value_ne_zero
    (powerPullback_volume_smul ζ) (hζ.ne_one hn')
  exact DiagonalAction.hasEllipticBundle hζ hn' isQuotientCoveringMap_base
    isLocalDiffeomorph_base L hp ht hπ ha

end CanonicalRoot

theorem HasTorusCover.hasEllipticBundle_of_not_torus (h : HasTorusCover E Y)
    (hE : finrank ℂ E = 2) (ht : ¬IsComplexTorus E Y) : HasEllipticBundle E Y := by
  have hn := h.canonicalOrder_pos
  have hne := mt (h.isComplexTorus_iff hE).mpr ht
  obtain ⟨f, hf, h₀⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y)).mpr (dvd_refl _))
  let s : canonicalPower E Y (canonicalOrder E Y) := ⟨f, hf⟩
  apply CanonicalRoot.hasEllipticBundle_of_torus (s := s) (hn := hn) (hs := h₀)
    (h.canonicalRoot_isComplexTorus hE rfl) hE
  omega

end ComplexGeometry
