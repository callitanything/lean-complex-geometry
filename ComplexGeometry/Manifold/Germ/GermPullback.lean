module

public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Transport of holomorphic local algebras
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace holomorphicGerms

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  {x : M} {p : M → N}

/-- Pullback at a point depends only on the holomorphic germ of the map there. -/
def pullback (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p x) :
    holomorphicGerms F (p x) →ₐ[ℂ] holomorphicGerms E x where
  toFun u := ⟨u.val.compTendsto p hp.continuousAt, by
    obtain ⟨f,hf,rfl⟩ := exists_rep u
    exact ⟨f ∘ p,hf.comp x hp,rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' u v := by
    obtain ⟨f,hf,rfl⟩ := exists_rep u
    obtain ⟨g,hg,rfl⟩ := exists_rep v
    rfl
  map_add' u v := by
    obtain ⟨f,hf,rfl⟩ := exists_rep u
    obtain ⟨g,hg,rfl⟩ := exists_rep v
    rfl
  commutes' _ := rfl

@[simp] theorem pullback_ofFun (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p x)
    {f : N → ℂ} (hf : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ f (p x)) :
    pullback hp (ofFun hf) = ofFun (hf.comp x hp) := rfl

theorem value_pullback (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p x)
    (u : holomorphicGerms F (p x)) :
    value (pullback hp u) = value u := by
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  rfl

variable (hp : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p x)

theorem bijective_pullback :
    Bijective (pullback hp.contMDiffAt) := by
  have hleft : hp.localInverse ∘ p =ᶠ[𝓝 x] id := hp.localInverse_eventuallyEq_left
  have hinv : Tendsto hp.localInverse (𝓝 (p x)) (𝓝 x) := by
    have he : hp.localInverse (p x) = x := hleft.self_of_nhds
    simpa only [he] using hp.contMDiffAt_localInverse.continuousAt.tendsto
  constructor
  · intro u v he
    obtain ⟨f,hf,rfl⟩ := exists_rep u
    obtain ⟨g,hg,rfl⟩ := exists_rep v
    rw [pullback_ofFun,pullback_ofFun,ofFun_eq_iff] at he
    rw [ofFun_eq_iff]
    filter_upwards [hinv.eventually he,hp.localInverse_eventuallyEq_right] with y hy hpy
    change f (p (hp.localInverse y)) = g (p (hp.localInverse y)) at hy
    change p (hp.localInverse y) = y at hpy
    rwa [hpy] at hy
  · intro z
    obtain ⟨f,hf,rfl⟩ := exists_rep z
    have he : hp.localInverse (p x) = x := hleft.self_of_nhds
    have hf' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f (hp.localInverse (p x)) := he.symm ▸ hf
    refine ⟨ofFun (hf'.comp _ hp.contMDiffAt_localInverse), ?_⟩
    rw [pullback_ofFun,ofFun_eq_iff]
    exact hleft.fun_comp f

def pullbackEquiv : holomorphicGerms F (p x) ≃ₐ[ℂ] holomorphicGerms E x :=
  AlgEquiv.ofBijective (pullback hp.contMDiffAt) (bijective_pullback hp)

def quotientPairEquiv {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (e : R ≃ₐ[ℂ] S) (u v : R) :
    (R ⧸ Ideal.span {u,v}) ≃ₐ[ℂ] (S ⧸ Ideal.span {e u,e v}) :=
  Ideal.quotientEquivAlg _ _ e (by rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]; rfl)

end holomorphicGerms

end ComplexGeometry
