module

import ComplexGeometry.Sheaf.Cohomology.Connecting.LiftDifference
public import ComplexGeometry.Sheaf.Stalk.StalkEvaluationExtension
public import ComplexGeometry.Sheaf.Stalk.StalkSection

/-!
# Comparing principal parts through a common extension of the structure sheaf
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {J Q : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}

local notation "OX" => SheafOfModules.unit (holomorphicStructureSheaf E X)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {f : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ J} [Mono f]
  {g : J ⟶ Q} {q : ∀ y, moduleStalk Q y}
  {F C : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace C] [ChartedSpace F C]
  {i : C → X} {u v d e : C → ℂ} {a b : ℂ} {z : C}

/-- After adding the evaluated value of a local lift of the fixed class,
the function is a quotient with the given denominator and prescribed
numerator value at a zero. Only the quotient off the zero set matters. -/
def RepresentsPrincipalPartAt (f : OX ⟶ J) [Mono f] (g : J ⟶ Q)
    (q : ∀ y, moduleStalk Q y) (i : C → X) (u d : C → ℂ) (a : ℂ) (z : C) : Prop :=
  ∃ w : ∀ y, moduleStalk J y, IsStalkSectionAt w (i z) ∧ moduleStalkMap (i z) g (w (i z)) = q (i z) ∧
    ∃ t : C → ℂ, ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ t z ∧ (d z = 0 → t z = a) ∧
      ∀ᶠ y in 𝓝 z, d y ≠ 0 →
        u y + stalkEvaluationExtension f (i y) (w (i y)) = t y / d y

theorem RepresentsPrincipalPartAt.comp
    {G D : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace D] [ChartedSpace G D]
    {k : D → C} {y : D} (h : RepresentsPrincipalPartAt (F := F) f g q i u d a (k y))
    (hk : ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,F) ∞ k y) :
    RepresentsPrincipalPartAt (F := G) f g q (i ∘ k) (u ∘ k) (d ∘ k) a y := by
  obtain ⟨w,hw,hg,t,ht,hv,hr⟩ := h
  exact ⟨w,hw,hg,t ∘ k,ht.comp y hk,hv,hk.continuousAt.tendsto.eventually hr⟩

/-- The common class disappears on taking the difference. The holomorphic
correction term is valid even at common zeros of the denominators. -/
theorem RepresentsPrincipalPartAt.sub
    {h : f ≫ g = 0} (hs : (ShortComplex.mk f g h).Exact)
    (hi : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i z)
    (hu : RepresentsPrincipalPartAt (F := F) f g q i u d a z)
    (hv : RepresentsPrincipalPartAt (F := F) f g q i v e b z) :
    ∃ r s t : C → ℂ, ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ r z ∧ ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ s z ∧
      ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ t z ∧ (d z = 0 → r z = a) ∧ (e z = 0 → s z = b) ∧
      ∀ᶠ y in 𝓝 z, d y ≠ 0 → e y ≠ 0 → u y - v y = r y / d y - s y / e y - t y := by
  obtain ⟨w,hw,hw',r,hr,ha,hu⟩ := hu
  obtain ⟨w',hw₁,hw₁',s,hs',hb,hv⟩ := hv
  have ht := contMDiffAt_stalkEvaluationExtension_sub f hs hw hw₁ (hw'.trans hw₁'.symm)
  refine ⟨r,s,_,hr,hs',ht.comp z hi,ha,hb,?_⟩
  filter_upwards [hu,hv] with y h₁ h₂
  intro hd he
  rw [← h₁ hd,← h₂ he,comp_apply]
  abel

end ComplexGeometry
