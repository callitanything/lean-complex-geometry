module

public import ComplexGeometry.Torus.EllipticCurve.Map
public import ComplexGeometry.Manifold.Covering.FiniteCover

/-!
# Nonzero holomorphic homomorphisms of elliptic curves are isogenies
-/

@[expose] public noncomputable section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {B K : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology K]

/-- An isogeny of elliptic curves presented as full lattice quotients. -/
def IsEllipticIsogeny (q : EllipticQuotient B →+ EllipticQuotient K) : Prop :=
  IsZLattice ℝ B ∧ IsZLattice ℝ K ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q ∧ Surjective q ∧ Finite q.ker

variable [IsZLattice ℝ B] [IsZLattice ℝ K]

theorem isEllipticIsogeny_of_ne_zero {q : EllipticQuotient B →+ EllipticQuotient K}
    (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hn : q ≠ 0) :
    IsEllipticIsogeny q ∧ IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q := by
  have hnc : ∃ x y, q x ≠ q y := by
    by_contra h
    push Not at h
    apply hn
    ext x
    simpa using h x 0
  have hlocal := isLocalDiffeomorph_ellipticMap hq hnc
  let : CompactSpace (EllipticQuotient B) := compactSpace_complexTorus B
  have hsurj : Surjective q := surjective_of_compact_localDiffeomorph hlocal
  have hfinite : Finite q.ker := by
    change Finite {x // q x = 0}
    exact (finiteCovering_of_compact_localDiffeomorph hlocal).2 0
  exact ⟨⟨inferInstance, inferInstance, hq, hsurj, hfinite⟩, hlocal⟩

end ComplexGeometry
