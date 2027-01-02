module

import ComplexGeometry.Algebra.Homological.Boundary.DerivedExact
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import Oka.CechSequence
public import ComplexGeometry.Algebra.Homological.Boundary.DerivedConnecting
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# Stalk exactness of the higher direct image sequence
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}

theorem preservesFiniteLimits_holomorphicPushforward :
    PreservesFiniteLimits (holomorphicPushforward hp) := by
  apply ((holomorphicPushforward hp).preservesFiniteLimits_tfae.out 1 4).mp
  intro D hD
  constructor
  · apply (Oka.Transfer.exact_iff _).mpr
    intro U s hs y hy
    obtain ⟨a,ha⟩ := Oka.Grauert.CoverComplex.leftLift hD
      (U := Oka.Transfer.pre (TopCat.ofHom ⟨p,hp.continuous⟩) U) (x := s) hs
    exact ⟨U,le_rfl,hy,a,ha.trans (Oka.Transfer.rst_id ((holomorphicPushforward hp).obj D.X₂) s).symm⟩
  · constructor
    intro Z a b he
    ext U x
    apply Oka.Grauert.Cech.inj hD.mono_f (Oka.Transfer.pre (TopCat.ofHom ⟨p,hp.continuous⟩) U.unop)
    exact congrArg (fun g ↦ g.val.app U x) he

/-- The map of higher direct images induced by the given module map. -/
abbrev higherDirectImageMap (q : ℕ) (f : A ⟶ B) :
    higherDirectImage hp A q ⟶ higherDirectImage hp B q :=
  ((holomorphicPushforward hp).rightDerived q).map f

abbrev higherDirectImageδ (h : S.ShortExact) (q : ℕ) :
    higherDirectImage hp S.X₃ q ⟶ higherDirectImage hp S.X₁ (q+1) :=
  rightDerivedδ h (holomorphicPushforward hp) q

variable (h : S.ShortExact)
include h

theorem higherDirectImageMap_exact (q : ℕ) (y : N) :
    Function.Exact (moduleStalkMap y (higherDirectImageMap hp q S.f))
      (moduleStalkMap y (higherDirectImageMap hp q S.g)) :=
  exact_moduleStalkMap y
    (ShortComplex.mk _ _ (rightDerivedMap_comp_map h (holomorphicPushforward hp) q))
    (rightDerivedMap_exact h (holomorphicPushforward hp) q)

theorem higherDirectImageMap_exact_δ (q : ℕ) (y : N) :
    Function.Exact (moduleStalkMap y (higherDirectImageMap hp q S.g))
      (moduleStalkMap y (higherDirectImageδ hp h q)) :=
  exact_moduleStalkMap y
    (ShortComplex.mk _ _ (rightDerivedMap_comp_δ h (holomorphicPushforward hp) q))
    (rightDerivedMap_exact_δ h (holomorphicPushforward hp) q)

theorem higherDirectImageδ_exact (q : ℕ) (y : N) :
    Function.Exact (moduleStalkMap y (higherDirectImageδ hp h q))
      (moduleStalkMap y (higherDirectImageMap hp (q+1) S.f)) :=
  exact_moduleStalkMap y
    (ShortComplex.mk _ _ (rightDerivedδ_comp_map h (holomorphicPushforward hp) q))
    (rightDerivedδ_exact h (holomorphicPushforward hp) q)

end ComplexGeometry
