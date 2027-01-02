module

public import ComplexGeometry.Manifold.Meromorphic.Pullback
import ComplexGeometry.Manifold.Germ.GermPersistence
import ComplexGeometry.Manifold.Meromorphic.FractionIdentity

/-!
# Local fractions and the pullback of global quotients
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open MeromorphicFunction

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  [ConnectedSpace X] (hs : Surjective p)

namespace MeromorphicFunction

open holomorphicGerms

/-- A local representative can be composed whenever its denominator
still gives a nonzero germ. The value at the center may vanish. -/
theorem RepresentsAt.pullback {f : meromorphicFunctions F Y} {a b : Y → ℂ} {x : X}
    (h : RepresentsAt F f.val a b (p x)) (hb : ¬ b ∘ p =ᶠ[𝓝 x] 0) :
    RepresentsAt E (meromorphicFunctions.pullback hp hs f).val (a ∘ p) (b ∘ p) x := by
  obtain ⟨c,d,hf,hu⟩ := meromorphicFunctions.isPullback_pullback hp hs f x
  have he := (hf.cross h).comp_tendsto (hp.continuous.tendsto x)
  obtain ⟨ha,hb',_⟩ := h
  have hc := ha.comp x hp.contMDiffAt
  have hd := hb'.comp x hp.contMDiffAt
  exact (hu.iff_cross hc hd ((ofFun_eq_zero_iff hd).not.mpr hb)).mpr he

end MeromorphicFunction

namespace meromorphicFunctions

open LineCocycle

theorem pullback_meromorphicQuotient {ι : Type*} {L : LineCocycle F Y ι} (s t : L.sections)
    (ht : Dense {y | t.val y ≠ 0}) :
    pullback hp hs (meromorphicQuotient s t ht) =
      meromorphicQuotient (L.pullbackSections hp s) (L.pullbackSections hp t)
        (dense_nonzero_pullbackSections hp t ht hs) :=
  (isPullback_pullback hp hs _).unique (isPullback_meromorphicQuotient hp s t ht _) hp.continuous

end meromorphicFunctions

end ComplexGeometry
