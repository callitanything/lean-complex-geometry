module

public import ComplexGeometry.Manifold.Meromorphic.Basic
import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Manifold.Germ.GermPersistence

/-!
# Equality of local quotient presentations by cross multiplication
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x a : M} {f g : M → ℂ}

namespace MeromorphicFunction

open holomorphicGerms

variable {u v : ∀ y : M, meromorphicGerms E y}
variable {p q : M → ℂ}

theorem RepresentsAt.iff_cross (h : RepresentsAt E u f g x)
    (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ p x) (hq : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ q x)
    (hn : ofFun hq ≠ 0) :
    RepresentsAt E u p q x ↔ f * q =ᶠ[𝓝 x] p * g := by
  obtain ⟨hf, hg, hg0, hu⟩ := h
  rw [← ofFun_eq_iff (hf.mul hq) (hp.mul hg)]
  change _ ↔ ofFun hf * ofFun hq = ofFun hp * ofFun hg
  rw [← injective_toFraction.eq_iff, map_mul, map_mul,
    ← div_eq_div_iff (toFraction_eq_zero_iff.not.mpr hg0) (toFraction_eq_zero_iff.not.mpr hn),
    ← hu]
  exact ⟨fun ⟨_, _, _, he⟩ ↦ he, fun he ↦ ⟨hp, hq, hn, he⟩⟩

theorem RepresentsAt.cross (h : RepresentsAt E u f g x) (k : RepresentsAt E u p q x) :
    f * q =ᶠ[𝓝 x] p * g := by
  obtain ⟨hp, hq, hn, he⟩ := k
  exact (h.iff_cross hp hq hn).mp ⟨hp, hq, hn, he⟩

/-- Any representation of one germ represents the same meromorphic function
in a neighborhood of that point. -/
theorem RepresentsAt.eventually {F : meromorphicFunctions E M}
    (h : RepresentsAt E F.val f g x) :
    ∀ᶠ y in 𝓝 x, RepresentsAt E F.val f g y := by
  obtain ⟨p, q, h'⟩ := meromorphicFunctions.exists_representatives F x
  have he := h'.self_of_nhds.cross h
  obtain ⟨hf, hg, hn, _⟩ := h
  filter_upwards [h', eventually_contMDiffAt_scalar hf, eventually_ne_zero_ofFun hg hn,
    eventually_eventually_nhds.mpr he] with y hy hfy hgy hey
  obtain ⟨hgy, hny⟩ := hgy
  exact (hy.iff_cross hfy hgy hny).mpr hey

end MeromorphicFunction

end ComplexGeometry
