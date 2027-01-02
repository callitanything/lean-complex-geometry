module

public import ComplexGeometry.Sheaf.Module.Local.GeneratorRelations
import ComplexGeometry.Sheaf.Support.PointCancellation
public import ComplexGeometry.Curve.Chart.SingleParameter
public import ComplexGeometry.Sheaf.Support.PointSupport
import ComplexGeometry.Curve.Germ.CurveFactor

/-!
# Repeated division of a relation by a local parameter
-/

public section

open Filter Function Set TopologicalSpace IsManifold CategoryTheory
open Oka.Transfer Oka.Stein.Thickening
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace HolomorphicModule

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ∞ X] [T2Space X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ X)}
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

theorem MinimalAt.exists_relation_div (hm : MinimalAt s x)
    (h : HasNoPointSections N) (e : V ≤ U) (hx : x ∈ V)
    {t : HolomorphicFunction ℂ V} (ht : IsSingleParameter t ⟨x, hx⟩)
    {f : I → HolomorphicFunction ℂ V} (hf : IsRelation s e f) :
    ∃ g : I → HolomorphicFunction ℂ V, IsRelation s e g ∧ ∀ i, f i = t * g i := by
  classical
  have hz : ∀ i, f i ⟨x, hx⟩ = 0 := hm e hx hf
  choose g hg using fun i ↦ (dvd_of_simple_zero_curve t (f i) ht.unique ht.simple).mpr (hz i)
  refine ⟨g, ?_, ?_⟩
  · apply h.eq_zero_of_smul_eq_zero ⟨x, hx⟩ t ht.unique
    change t • (∑ i, g i • restrict N e (s i)) = 0
    rw [Finset.smul_sum]
    change (∑ i, t • (g i • restrict N e (s i))) = 0
    simp_rw [← mul_smul, ← hg]
    exact hf
  · intro i
    exact hg i

/-- With no sections supported at a point, a relation among minimal
generators is zero to infinite order at that point. -/
theorem MinimalAt.order_relation_eq_top (hm : MinimalAt s x)
    (h : HasNoPointSections N) (e : V ≤ U) (hx : x ∈ V)
    {t : HolomorphicFunction ℂ V} (ht : IsSingleParameter t ⟨x, hx⟩)
    {f : I → HolomorphicFunction ℂ V} (hf : IsRelation s e f) (i : I) :
    curveOrderAt (f i) ⟨x, hx⟩ = ⊤ := by
  apply ENat.eq_top_iff_forall_ge.mpr
  intro n
  induction n generalizing f with
  | zero => exact zero_le
  | succ n ih =>
    obtain ⟨g, hg, he⟩ := hm.exists_relation_div h e hx ht hf
    rw [he i]
    change (↑(n + 1) : ℕ∞) ≤ curveOrderAt (fun z ↦ t z * g i z) ⟨x, hx⟩
    rw [curveOrderAt_mul t.contMDiff.contMDiffAt (g i).contMDiff.contMDiffAt, ht.simple]
    have hi := ih hg
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_left hi 1

end HolomorphicModule

end ComplexGeometry
