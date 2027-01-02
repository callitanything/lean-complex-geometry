module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Proper discontinuity for triangular displacement maps
-/

public section

open Set

namespace ComplexGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H]

theorem properlyDiscontinuousSMul_of_fiber_displacement
    {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    (B : Submodule ℤ E) (F : Submodule ℤ H) [DiscreteTopology B] [DiscreteTopology F]
    (a : G → B) (b : G → H) (q : B → H) (hb : ∀ g, b g - q (a g) ∈ F)
    (hinj : ∀ g h, a g = a h → b g = b h → g = h)
    (d : X × X → E) (e : X × X → H) (hd : Continuous d) (he : Continuous e)
    (hd' : ∀ (g : G) (x : X), d (x, g • x) = (a g : E))
    (he' : ∀ (g : G) (x : X), e (x, g • x) = b g) :
    ProperlyDiscontinuousSMul G X := by
  classical
  refine ⟨?_⟩
  intro K T hK hT
  let C : Set E := d '' (K ×ˢ T)
  let D : Set H := e '' (K ×ˢ T)
  have hC : IsCompact C := (hK.prod hT).image hd
  have hD : IsCompact D := (hK.prod hT).image he
  let V : Set B := {u | (u : E) ∈ C}
  have hV : V.Finite :=
    (B.toAddSubgroup.isClosed_of_discreteTopology.isClosedEmbedding_subtypeVal.isCompact_preimage hC).finite_of_discrete
  let Q : Set H := q '' V
  have hQ : IsCompact Q := (hV.image q).isCompact
  let Z : Set H := (fun p : H × H => p.1 - p.2) '' (D ×ˢ Q)
  have hZ : IsCompact Z := (hD.prod hQ).image (continuous_fst.sub continuous_snd)
  let W : Set F := {v | (v : H) ∈ Z}
  have hW : W.Finite :=
    (F.toAddSubgroup.isClosed_of_discreteTopology.isClosedEmbedding_subtypeVal.isCompact_preimage hZ).finite_of_discrete
  let φ : G → B × F := fun g => (a g, ⟨b g - q (a g), hb g⟩)
  have hφ : Function.Injective φ := by
    intro g h hh
    have ha : a g = a h := congrArg Prod.fst hh
    have hv : b g - q (a g) = b h - q (a h) := congrArg (fun p : B × F => (p.2 : H)) hh
    apply hinj g h ha
    rw [ha] at hv
    exact sub_left_injective hv
  apply ((hV.prod hW).preimage hφ.injOn).subset
  intro g hg
  obtain ⟨_, ⟨x, hx, hxy⟩, hy⟩ := hg
  have hxt : g • x ∈ T := by
    change g • x = _ at hxy
    exact hxy.symm ▸ hy
  have hav : a g ∈ V := by
    refine ⟨(x, g • x), ⟨hx, hxt⟩, hd' g x⟩
  have hbd : b g ∈ D := by
    refine ⟨(x, g • x), ⟨hx, hxt⟩, he' g x⟩
  refine ⟨hav, ?_⟩
  change b g - q (a g) ∈ Z
  exact ⟨(b g, q (a g)), ⟨hbd, ⟨a g, hav, rfl⟩⟩, rfl⟩

end ComplexGeometry
