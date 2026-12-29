module

public import ComplexGeometry.Manifold.Meromorphic.PullbackRelation
public import ComplexGeometry.Manifold.Germ.GermPullback

/-!
# Local biholomorphisms and meromorphic germs
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open holomorphicGerms MeromorphicFunction

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]
  {p : M → N}
  {x : M}

namespace meromorphicGerms

variable (hp : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p x)

/-- Pull back fractions by transporting both holomorphic germs.
In particular the denominator is allowed to vanish at the base point. -/
def pullbackEquiv : meromorphicGerms F (p x) ≃ₐ[ℂ] meromorphicGerms E x :=
  IsFractionRing.algEquivOfAlgEquiv (holomorphicGerms.pullbackEquiv hp)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ N] in
theorem pullbackEquiv_toFraction (a : holomorphicGerms F (p x)) :
    pullbackEquiv hp (toFraction F (p x) a) =
      toFraction E x (holomorphicGerms.pullback hp.contMDiffAt a) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap (holomorphicGerms.pullbackEquiv hp) a

theorem pullbackEquiv_eq_of_representsAt
    {u : ∀ z : M, meromorphicGerms E z} {v : ∀ y : N, meromorphicGerms F y}
    {f g : N → ℂ} (hv : RepresentsAt F v f g (p x))
    (hu : RepresentsAt E u (f ∘ p) (g ∘ p) x) :
    pullbackEquiv hp (v (p x)) = u x := by
  obtain ⟨hf,hg,_,he⟩ := hv
  obtain ⟨_,_,_,he'⟩ := hu
  rw [he, map_div₀, pullbackEquiv_toFraction, pullbackEquiv_toFraction, he']
  rfl

theorem pullbackEquiv_eq_of_isPullback
    {f : meromorphicFunctions F N} {u : meromorphicFunctions E M}
    (h : meromorphicFunctions.IsPullback p f u) :
    pullbackEquiv hp (f.val (p x)) = u.val x := by
  obtain ⟨_,_,hf,hu⟩ := h x
  exact pullbackEquiv_eq_of_representsAt hp hf hu

end meromorphicGerms

end ComplexGeometry
