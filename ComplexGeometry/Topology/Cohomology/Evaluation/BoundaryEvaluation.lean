module

public import ComplexGeometry.Topology.Cohomology.Evaluation.ChainEvaluation

/-!
# Integral evaluation and the connecting morphism

Descend a functional vanishing on a subcomplex. When its pullback has
a primitive, the evaluation on relative homology can be read on the
connecting image with the sign of Mathlib's short exact sequence.
-/

public section

open CategoryTheory ANNS ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open scoped Simplicial Classical

namespace ComplexGeometry.Singular

variable {G : Type} [AddCommGroup G] {n : ℕ}
  {S : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)}

theorem exists_quotient_cocycle (hS : S.ShortExact)
    (z : S.X₂.X n →ₗ[ℤ] G) (hz : complexDifferential S.X₂ G n z = 0)
    (hzero : z.comp (S.f.f n).hom = 0) :
    ∃ c : S.X₃.X n →ₗ[ℤ] G, complexDifferential S.X₃ G n c = 0 ∧
      c.comp (S.g.f n).hom = z := by
  let T := S.map (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n)
  have hT : T.ShortExact := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n
  have hzero' : T.f ≫ ModuleCat.ofHom z = 0 := by
    apply ModuleCat.hom_ext
    exact hzero
  let q := CategoryTheory.Limits.CokernelCofork.IsColimit.desc' hT.gIsCokernel
    (ModuleCat.ofHom z) hzero'
  let c : S.X₃.X n →ₗ[ℤ] G := q.val.hom
  have hc : c.comp (S.g.f n).hom = z := by
    exact congrArg (fun k ↦ k.hom) q.property
  refine ⟨c, ?_, hc⟩
  apply LinearMap.ext
  intro v
  have hT' := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS (n+1)
  let : Epi (S.g.f (n+1)) := hT'.epi_g
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (S.g.f (n+1))).mp inferInstance v
  have hcomm := ConcreteCategory.congr_hom (S.g.comm (n+1) n) w
  simp only [ModuleCat.comp_apply] at hcomm
  have hh := DFunLike.congr_fun hz w
  change c (S.X₃.d (n+1) n (S.g.f (n+1) w)) = 0
  rw [hcomm]
  change (c.comp (S.g.f n).hom) (S.X₂.d (n+1) n w) = 0
  rw [hc]
  exact hh

theorem chainEval_boundary (hS : S.ShortExact)
    (c : S.X₃.X (n+1) →ₗ[ℤ] G) (hc : complexDifferential S.X₃ G (n+1) c = 0)
    (a : S.X₂.X n →ₗ[ℤ] G)
    (ha : complexDifferential S.X₂ G n a = c.comp (S.g.f (n+1)).hom)
    (b : S.X₁.X n →ₗ[ℤ] G) (hb : complexDifferential S.X₁ G n b = 0)
    (h : a.comp (S.f.f n).hom = b) (u : S.X₃.homology (n+1)) :
    chainEval (K := S.X₃) c hc u =
      chainEval (K := S.X₁) b hb (hS.δ (n+1) n (by simp) u) := by
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (S.X₃.homologyπ (n+1))).mp inferInstance u
  let x₃ := S.X₃.iCycles (n+1) v
  have hx₃ : S.X₃.d (n+1) n x₃ = 0 := by
    have hh := ConcreteCategory.congr_hom (S.X₃.iCycles_d (n+1) n) v
    simp only [ModuleCat.comp_apply] at hh
    change S.X₃.d (n+1) n (S.X₃.iCycles (n+1) v) = 0 at hh
    exact hh
  have hT₃ := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS (n+1)
  let : Epi (S.g.f (n+1)) := hT₃.epi_g
  obtain ⟨x₂, hx₂⟩ := (ModuleCat.epi_iff_surjective (S.g.f (n+1))).mp inferInstance x₃
  have hcomm := ConcreteCategory.congr_hom (S.g.comm (n+1) n) x₂
  simp only [ModuleCat.comp_apply] at hcomm
  have hxzero : S.g.f n (S.X₂.d (n+1) n x₂) = 0 := by
    rw [← hcomm, hx₂]
    exact hx₃
  have hT₁ := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hT₁.exact
  obtain ⟨x₁, hx₁⟩ := (hex _).mp hxzero
  have hδ := hS.δ_apply (n+1) n (by simp) x₃ hx₃ x₂ hx₂ x₁ hx₁
    ((ComplexShape.down ℕ).next n) rfl
  have hv : S.X₃.cyclesMk x₃ n (by simp) hx₃ = v := by
    apply (ModuleCat.mono_iff_injective (S.X₃.iCycles (n+1))).mp inferInstance
    exact S.X₃.i_cyclesMk x₃ n (by simp) hx₃
  rw [hv] at hδ
  change hS.δ (n+1) n (by simp) (S.X₃.homologyπ (n+1) v) = _ at hδ
  rw [hδ, chainEval_homologyπ]
  change c x₃ = chainEval (K := S.X₁) b hb (S.X₁.homologyπ n _)
  rw [chainEval_homologyπ]
  have hdz := hS.d_eq_zero_of_f_eq_d_apply (n+1) n x₂ x₁ hx₁ ((ComplexShape.down ℕ).next n)
  have hi := S.X₁.i_cyclesMk x₁ ((ComplexShape.down ℕ).next n) rfl hdz
  change S.X₁.iCycles n (S.X₁.cyclesMk x₁ ((ComplexShape.down ℕ).next n) rfl hdz) = x₁ at hi
  rw [hi]
  have ha' := DFunLike.congr_fun ha x₂
  have h' := DFunLike.congr_fun h x₁
  change a (S.X₂.d (n+1) n x₂) = c (S.g.f (n+1) x₂) at ha'
  change a (S.f.f n x₁) = b x₁ at h'
  rw [← hx₁] at ha'
  rw [hx₂] at ha'
  exact ha'.symm.trans h'

end ComplexGeometry.Singular
