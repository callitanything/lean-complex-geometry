module

public import ComplexGeometry.Topology.FibreBundle.Transport.HomologyTransport
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Monodromy and invariant periods
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

namespace HasLocalProducts

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
  {p : C(X, B)} (h : HasLocalProducts p)

/-- The monodromy representation on the rational homology of the fibre.
Multiplication follows the convention of `FundamentalGroup.mul_def`. -/
def monodromy (h : HasLocalProducts p) (a : B) [CompactSpace ↥(p ⁻¹' {a})] (n : ℕ) :
    FundamentalGroup B a →* Module.End ℚ (RationalHomology ↥(p ⁻¹' {a}) n) := by
  let A : Path.Homotopic.Quotient a a → Module.End ℚ (RationalHomology ↥(p ⁻¹' {a}) n) :=
    Quotient.lift (fun γ ↦ h.pathAction γ n) (fun _ _ hγ ↦ h.pathAction_congr hγ n)
  refine { toFun := fun g ↦ A g.toPath, map_one' := ?_, map_mul' := ?_ }
  · change h.pathAction (Path.refl a) n = LinearMap.id
    exact h.pathAction_refl n
  · intro g k
    obtain ⟨γ, hγ⟩ := Quotient.mk_surjective g.toPath
    obtain ⟨δ, hδ⟩ := Quotient.mk_surjective k.toPath
    have hg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
      congrArg FundamentalGroup.fromPath hγ
    have hk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = k :=
      congrArg FundamentalGroup.fromPath hδ
    subst g
    subst k
    change h.pathAction (δ.trans γ) n = (h.pathAction γ n).comp (h.pathAction δ n)
    exact h.pathAction_trans δ γ n

variable {a : B} [CompactSpace ↥(p ⁻¹' {a})]

theorem monodromy_mk (γ : Path a a) (n : ℕ) :
    h.monodromy a n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      h.pathAction γ n := by
  rfl

/-- Functionals invariant under transport around every loop. -/
def invariantPeriods (h : HasLocalProducts p) (a : B) [CompactSpace ↥(p ⁻¹' {a})] (n : ℕ) :
    Submodule ℚ (Module.Dual ℚ (RationalHomology ↥(p ⁻¹' {a}) n)) := by
  refine {
    carrier := {f | ∀ g, f.comp (h.monodromy a n g) = f}
    zero_mem' := by
      intro g
      ext x
      rfl
    add_mem' := by
      intro f k hf hk g
      ext x
      change f ((h.monodromy a n g) x) + k ((h.monodromy a n g) x) = f x + k x
      have hf' : f ((h.monodromy a n g) x) = f x := DFunLike.congr_fun (hf g) x
      have hk' : k ((h.monodromy a n g) x) = k x := DFunLike.congr_fun (hk g) x
      rw [hf', hk']
    smul_mem' := by
      intro r f hf g
      ext x
      change r • f ((h.monodromy a n g) x) = r • f x
      have hf' : f ((h.monodromy a n g) x) = f x := DFunLike.congr_fun (hf g) x
      rw [hf'] }

theorem mem_invariantPeriods_iff {n : ℕ} {f : Module.Dual ℚ (RationalHomology ↥(p ⁻¹' {a}) n)} :
    f ∈ h.invariantPeriods a n ↔ ∀ g, f.comp (h.monodromy a n g) = f := by
  rfl

theorem mem_invariantPeriods_iff_paths {n : ℕ}
    {f : Module.Dual ℚ (RationalHomology ↥(p ⁻¹' {a}) n)} :
    f ∈ h.invariantPeriods a n ↔ ∀ γ : Path a a, f.comp (h.pathAction γ n) = f := by
  rw [mem_invariantPeriods_iff]
  constructor
  · intro hf γ
    simpa only [monodromy_mk] using hf (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  · intro hf g
    obtain ⟨γ, hγ⟩ := Quotient.mk_surjective g.toPath
    have hg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
      congrArg FundamentalGroup.fromPath hγ
    rw [← hg, monodromy_mk]
    exact hf γ

end HasLocalProducts

end ComplexGeometry
