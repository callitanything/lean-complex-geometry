module

import ComplexGeometry.Manifold.Meromorphic.FractionIdentity
public import ComplexGeometry.Manifold.Meromorphic.Basic

/-!
# Common representatives for meromorphic functions and their pullbacks
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.meromorphicFunctions

open MeromorphicFunction

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {p : X → Y} {f g : meromorphicFunctions F Y} {u v : meromorphicFunctions E X}

/-- At every source point the two meromorphic functions share a common
local fraction. Its denominator must be a nonzero germ on each side. -/
def IsPullback (p : X → Y) (f : meromorphicFunctions F Y) (u : meromorphicFunctions E X) :
    Prop :=
  ∀ x, ∃ a b : Y → ℂ, RepresentsAt F f.val a b (p x) ∧
    RepresentsAt E u.val (a ∘ p) (b ∘ p) x

theorem IsPullback.unique (h : IsPullback p f u) (h' : IsPullback p f v)
    (hp : Continuous p) : u = v := by
  apply Subtype.ext
  funext x
  obtain ⟨a,b,ha,hu⟩ := h x
  obtain ⟨c,d,hc,⟨hm,hn,hd,hv⟩⟩ := h' x
  have he : (a ∘ p) * (d ∘ p) =ᶠ[𝓝 x] (c ∘ p) * (b ∘ p) :=
    (ha.cross hc).comp_tendsto (hp.tendsto x)
  obtain ⟨_,_,_,hxu⟩ := (hu.iff_cross hm hn hd).mpr he
  exact hxu.trans hv.symm

theorem isPullback_algebraMap (p : X → Y) (c : ℂ) :
    IsPullback p (algebraMap ℂ (meromorphicFunctions F Y) c)
      (algebraMap ℂ (meromorphicFunctions E X) c) :=
  fun x ↦ ⟨fun _ ↦ c,1,representsAt_const c (p x),representsAt_const c x⟩

theorem IsPullback.add (h : IsPullback p f u) (h' : IsPullback p g v) :
    IsPullback p (f + g) (u + v) := by
  intro x
  obtain ⟨a,b,hf,hu⟩ := h x
  obtain ⟨c,d,hg,hv⟩ := h' x
  exact ⟨a * d + b * c,b * d,hf.add hg,hu.add hv⟩

theorem IsPullback.mul (h : IsPullback p f u) (h' : IsPullback p g v) :
    IsPullback p (f * g) (u * v) := by
  intro x
  obtain ⟨a,b,hf,hu⟩ := h x
  obtain ⟨c,d,hg,hv⟩ := h' x
  exact ⟨a * c,b * d,hf.mul hg,hu.mul hv⟩

end ComplexGeometry.meromorphicFunctions
