module

public import ComplexGeometry.Manifold.Meromorphic.PullbackRelation
import ComplexGeometry.Manifold.Germ.GermPersistence
import ComplexGeometry.Manifold.Meromorphic.FractionIdentity

/-!
# Choosing the local representative of a meromorphic pullback
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.meromorphicFunctions

open holomorphicGerms MeromorphicFunction

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {p : X → Y} {f : meromorphicFunctions F Y} {u : meromorphicFunctions E X}

theorem IsPullback.representsAt (h : IsPullback p f u)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {a b : Y → ℂ} {x : X} (hr : RepresentsAt F f.val a b (p x))
    (hn : ¬ (b ∘ p) =ᶠ[𝓝 x] 0) :
    RepresentsAt E u.val (a ∘ p) (b ∘ p) x := by
  obtain ⟨c,d,h₁,h₂⟩ := h x
  have he : (c ∘ p) * (b ∘ p) =ᶠ[𝓝 x] (a ∘ p) * (d ∘ p) :=
    (h₁.cross hr).comp_tendsto (hp.continuous.tendsto x)
  obtain ⟨ha,hb,_⟩ := hr
  exact (h₂.iff_cross (ha.comp x (hp x)) (hb.comp x (hp x))
    ((ofFun_eq_zero_iff _).not.mpr hn)).mpr he

end ComplexGeometry.meromorphicFunctions
