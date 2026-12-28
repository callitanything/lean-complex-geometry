module

public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# Coefficients of a divisible section in a minimal generating tuple
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer Oka.Stein.Thickening
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

theorem MinimalAt.coeff_zero_of_dvd (hm : MinimalAt s x) (hg : Generates N s)
    (j : V ≤ U) (hx : x ∈ V) (f : I → HolomorphicFunction E V)
    (r : HolomorphicFunction E V) (hr : r ⟨x, hx⟩ = 0) (t : onOpen N V)
    (he : (∑ i, f i • restrict N j (s i)) = r • t) :
    ∀ i, f i ⟨x, hx⟩ = 0 := by
  classical
  obtain ⟨W, k, hw, a, ha⟩ := hg.expand j t x hx
  change I → HolomorphicFunction E W at a
  change (∑ i, a i • restrict N (k.trans j) (s i)) = restrict N k t at ha
  have hre : (∑ i, holomorphicRestrict k (f i) • restrict N (k.trans j) (s i)) =
      holomorphicRestrict k r • restrict N k t := by
    have hh := congrArg (restrict N k) he
    simpa only [map_sum, map_smulₛₗ, restrict_restrict] using hh
  have hrel : IsRelation s (k.trans j)
      (fun i ↦ holomorphicRestrict k (f i) - holomorphicRestrict k r * a i) := by
    change (∑ i, (holomorphicRestrict k (f i) - holomorphicRestrict k r * a i) •
      restrict N (k.trans j) (s i)) = 0
    simp_rw [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ha, hre, sub_self]
  intro i
  have hz := hm (k.trans j) hw hrel i
  simpa [hr] using hz

theorem Independent.minimalAt (h : Independent s) (x : X) :
    MinimalAt s x := by
  intro V e hx f hf i
  have hi := h e hf i
  rw [hi]
  rfl

end HolomorphicModule

end ComplexGeometry
