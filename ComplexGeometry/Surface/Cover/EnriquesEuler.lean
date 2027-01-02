module

public import ComplexGeometry.Manifold.Canonical.Cover.ComponentEuler
public import ComplexGeometry.Surface.Classification.Table.EulerBetti
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Manifold.Canonical.Cover.ComponentVolume
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Fibration.SurfaceFiber.SurfaceBetti
import ComplexGeometry.Topology.Betti.BettiDuality
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere

/-!
# Euler characteristic and second Betti numbers on an Enriques double cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CanonicalRoot

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {n : ℕ} {s : canonicalPower E X n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

theorem eulerChar_component_enriques (h : IsEnriquesSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (component a)
    eulerChar (component a) = 2 * eulerChar X := by
  simpa only [h.2.2, Nat.cast_ofNat] using a.eulerChar_component

theorem four_le_eulerChar_component (h : IsEnriquesSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (component a)
    4 ≤ eulerChar (component a) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (component a)
  have hX : 2 ≤ eulerChar X := two_le_eulerChar_of_firstBettiNumber_zero h.1.dimension h.2.1
  change 4 ≤ eulerChar (component a)
  rw [a.eulerChar_component_enriques h]
  omega

/-- The two entries of Table 10 for a double cover and its base
are equivalent numerical claims. -/
theorem eulerChar_component_eq_twentyFour_iff (h : IsEnriquesSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (component a)
    eulerChar (component a) = 24 ↔ eulerChar X = 12 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (component a)
  change eulerChar (component a) = 24 ↔ eulerChar X = 12
  rw [a.eulerChar_component_enriques h]
  omega

theorem secondBetti_component_of_k3 (h : IsEnriquesSurface E X)
    (hk : IsK3Surface E (component a)) :
    bettiNumber (component a) 2 = 2 * bettiNumber X 2 + 2 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (component a)
  have he : eulerChar (component a) = 2 * eulerChar X := a.eulerChar_component_enriques h
  rw [← topologicalEulerChar_eq_eulerChar (component a), ← topologicalEulerChar_eq_eulerChar X,
    surface_eulerChar h.1.dimension, surface_eulerChar h.1.dimension, h.2.1,
    hk.firstBettiNumber_eq_zero, ENat.toNat_zero] at he
  have hnat : (bettiNumber (component a) 2).toNat = 2 * (bettiNumber X 2).toNat + 2 := by
    omega
  have he' := congrArg (fun k : ℕ ↦ (k : ℕ∞)) hnat
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    ENat.natCast_toNat (bettiNumber_ne_top_of_finiteCW _ _)] using he'

end ComplexGeometry.CanonicalRoot
