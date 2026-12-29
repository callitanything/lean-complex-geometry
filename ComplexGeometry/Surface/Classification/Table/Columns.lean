module

public import ComplexGeometry.Surface.Classification.Table.Numbers

/-!
# Restrictions in the dimension, first Betti number and order columns
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.SurfaceClass

open scoped ENat

/-- The possible values column in Table 10 gives a necessary condition.
This predicate makes no assertion about examples realizing those values. -/
def PermitsAlgebraicDimension (c : SurfaceClass) (a : Cardinal.{0}) : Prop :=
  match c with
  | .rational | .ruled | .enriques | .bielliptic | .generalType => a = 2
  | .classVII => a = 0 ∨ a = 1
  | .kodaira => a = 1
  | .k3 | .torus => a = 0 ∨ a = 1 ∨ a = 2
  | .properlyElliptic => a = 1 ∨ a = 2

/-- Table 10 lists no restriction in the properly elliptic row.
The witness in the ruled row can be taken to be the actual base genus. -/
def PermitsFirstBettiNumber (c : SurfaceClass) (b : ℕ∞) : Prop :=
  match c with
  | .rational | .enriques | .k3 => b = 0
  | .classVII => b = 1
  | .ruled => ∃ g : ℕ, 0 < g ∧ b = ((2 * g : ℕ) : ℕ∞)
  | .bielliptic => b = 2
  | .kodaira => b = 3 ∨ b = 1
  | .torus => b = 4
  | .properlyElliptic => True
  | .generalType => ∃ q : ℕ, b = ((2 * q : ℕ) : ℕ∞)

/-- The order refers to the canonical bundle of a minimal model.
Zero denotes infinite order. A positive order agrees with the first
positive degree of a nonzero plurigenus, even on the original surface.
A positive number of blowups makes the canonical bundle on the source
of the contraction map have infinite order. -/
def PermitsCanonicalOrder (c : SurfaceClass) (b : ℕ∞) (n : ℕ) : Prop :=
  match c with
  | .enriques => n = 2
  | .bielliptic => n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6
  | .kodaira => (b = 3 ∧ n = 1) ∨ (b = 1 ∧ (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6))
  | .k3 | .torus => n = 1
  | .rational | .classVII | .ruled | .properlyElliptic | .generalType => n = 0

end ComplexGeometry.SurfaceClass
