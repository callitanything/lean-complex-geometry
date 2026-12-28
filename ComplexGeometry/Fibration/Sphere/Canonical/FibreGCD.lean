module

public import ComplexGeometry.Curve.Sphere.LineBundle.Point
public import ComplexGeometry.Divisor.Factorization.ComponentGCD

/-!
# Coprime multiplicities of two distinct fibres over the projective line

The two pullbacks share the pullback of the hyperplane bundle. No
choice of compatible divisor classes on the base remains.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle Function.locallyFinsuppWithin
open scoped Classical

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] {p : M → RiemannSphere}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

variable [SecondCountableTopology M] [ConnectedSpace M] [T2Space M]
  (hs : Surjective p) (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

include e hp hs hpr hconn

theorem coprime_fibre_gcd [Subsingleton (FirstHomology M)]
    {J K : Type*} [Fintype J] [Fintype K] [Nonempty J] {α : J → Type*} {β : K → Type*}
    {L : ∀ j, LineCocycle E M (α j)} {N : ∀ i, LineCocycle E M (β i)}
    {s : ∀ j, (L j).sections} {t : ∀ i, (N i).sections} {m : J → ℕ} {n : K → ℕ}
    {a b : RiemannSphere} (hab : a ≠ b) (hm : ∀ j, 0 < m j)
    (hu' : Presents L s m (hyperplane.pullbackSections hp (pointSection a)))
    (hv' : Presents N t n (hyperplane.pullbackSections hp (pointSection b))) :
    (Finset.univ.gcd m).Coprime (Finset.univ.gcd n) := by
  let _ : Nontrivial RiemannSphere := ⟨⟨infinity, ↑(0 : ℂ), OnePoint.infty_ne_coe 0⟩⟩
  exact coprime_gcd_of_presentations e hp hs hpr hconn hm
    (pointSection_isPointSection a).simple ((pointSection_ne_zero_iff b a).mpr hab) hu' hv'

end ComplexGeometry.RiemannSphere
