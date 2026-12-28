module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealUpperAffine
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Topology.FiberBundle.Basic

/-!
# Holomorphic coordinates with real affine transitions

The coordinates are scalar functions. The source can have any complex
dimension. A coordinate must be nonconstant as a germ at each point of
its domain. Intersections need not be connected.
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {X E I : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I}

structure UpperAtlas (C : ModelWithCorners ℂ E I) (X : Type*) [TopologicalSpace X]
    [ChartedSpace I X] where
  domain : X → Set X
  isOpen : ∀ i, IsOpen (domain i)
  mem : ∀ i, i ∈ domain i
  w : X → X → ℂ
  pos : ∀ i x, x ∈ domain i → 0 < (w i x).im
  holomorphic : ∀ i x, x ∈ domain i → ContMDiffAt C 𝓘(ℂ, ℂ) ∞ (w i) x
  nonconstant : ∀ i x, x ∈ domain i → ¬ ∀ᶠ y in 𝓝 x, w i y = w i x
  transition : ∀ i j x, x ∈ domain i → x ∈ domain j →
    ∃ g : RealUpperAffine, ∀ᶠ y in 𝓝 x, w i y = g.act (w j y)

namespace UpperAtlas

variable (D : UpperAtlas C X)

open Classical in
def change (i j x : X) : RealUpperAffine :=
  if h : x ∈ D.domain i ∩ D.domain j then (D.transition i j x h.1 h.2).choose else 1

theorem change_germ {i j x : X} (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) :
    ∀ᶠ y in 𝓝 x, D.w i y = (D.change i j x).act (D.w j y) := by
  rw [change, dite_eq_left (show x ∈ D.domain i ∩ D.domain j from ⟨hi, hj⟩)]
  exact (D.transition i j x hi hj).choose_spec

theorem change_unique {i j x : X} (hi : x ∈ D.domain i) (hj : x ∈ D.domain j)
    {g : RealUpperAffine} (he : ∀ᶠ y in 𝓝 x, D.w i y = g.act (D.w j y)) :
    D.change i j x = g := by
  apply RealUpperAffine.ext_germ (D.nonconstant _ _ hj)
  filter_upwards [D.change_germ hi hj, he] with y hy hy'
  exact hy.symm.trans hy'

theorem change_local {i j x : X} (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) :
    ∀ᶠ y in 𝓝 x, D.change i j y = D.change i j x := by
  filter_upwards [(D.isOpen i).mem_nhds hi, (D.isOpen j).mem_nhds hj,
    eventually_eventually_nhds.mpr (D.change_germ hi hj)] with y hy hy' he
  exact D.change_unique hy hy' he

theorem change_self {i x : X} (hi : x ∈ D.domain i) : D.change i i x = 1 :=
  D.change_unique hi hi (Eventually.of_forall fun _ ↦ (RealUpperAffine.act_one _).symm)

theorem change_mul {i j k x : X}
    (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) (hk : x ∈ D.domain k) :
    D.change i j x * D.change j k x = D.change i k x := by
  symm
  apply D.change_unique hi hk
  filter_upwards [D.change_germ hi hj, D.change_germ hj hk] with y h₁ h₂
  rw [RealUpperAffine.act_mul, ← h₂, ← h₁]

def core : FiberBundleCore X X RealUpperAffine where
  baseSet := D.domain
  isOpen_baseSet := D.isOpen
  indexAt := id
  mem_baseSet_at := D.mem
  coordChange i j x g := g * D.change i j x
  coordChange_self _ _ hi _ := by rw [D.change_self hi, mul_one]
  continuousOn_coordChange := by
    intro i j z hz
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.congr (continuousAt_const (y := z.2 * D.change i j z.1))
    filter_upwards [continuousAt_fst.eventually (D.change_local hz.1.1 hz.1.2),
      continuousAt_snd.eventually (show ∀ᶠ g in 𝓝 z.2, g = z.2 by simp [nhds_discrete])] with y hy hy'
    exact (congrArg₂ (· * ·) hy' hy).symm
  coordChange_comp := by
    intro i j k x hx g
    rw [mul_assoc, D.change_mul hx.1.1 hx.1.2 hx.2]

end UpperAtlas

end ComplexGeometry
