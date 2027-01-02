module

public import ComplexGeometry.Curve.Divisor.DivisorMeromorphic
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.Curve.Divisor.WeilComparison

/-!
# The vector sheaf of a divisor line

The equivalence of sections commutes with restriction, giving an
isomorphism between the vector sheaf of the cocycle and the sheaf
of normalized meromorphic functions.
-/

public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.RiemannSurface

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] (D : Function.locallyFinsupp B ℤ) (U : Opens B)

/-- The linear equivalence between cocycle sections and divisor sections on an open set. -/
@[expose] def divisorSectionsEquiv :
    (line D).sectionsOn U ≃ₗ[ℂ] divisorSections (toWeil D) U := by
  classical
  let f : (line D).sectionsOn U → divisorSections (toWeil D) U :=
    fun s ↦ (existsUnique_divisorSection_of_cocycle D U s).exists.choose
  let g : divisorSections (toWeil D) U → (line D).sectionsOn U :=
    fun s ↦ (existsUnique_cocycle_of_divisorSection D U s).exists.choose
  have hf (s : (line D).sectionsOn U) :
      ∀ x : U, D x.val = 0 → (f s).val x = s.val x :=
    (existsUnique_divisorSection_of_cocycle D U s).exists.choose_spec
  have hg (s : divisorSections (toWeil D) U) :
      ∀ x : U, D x.val = 0 → (g s).val x = s.val x :=
    (existsUnique_cocycle_of_divisorSection D U s).exists.choose_spec
  refine { toFun := f
           invFun := g
           left_inv := ?_
           right_inv := ?_
           map_add' := ?_
           map_smul' := ?_ }
  · intro s t
    apply (existsUnique_divisorSection_of_cocycle D U (s + t)).unique
    · exact hf (s + t)
    · intro x hx
      change (f s).val x + (f t).val x = s.val x + t.val x
      rw [hf s x hx, hf t x hx]
  · intro c s
    apply (existsUnique_divisorSection_of_cocycle D U (c • s)).unique
    · exact hf (c • s)
    · intro x hx
      change c * (f s).val x = c * s.val x
      rw [hf s x hx]
  · intro s
    apply (existsUnique_cocycle_of_divisorSection D U (f s)).unique
    · exact hg (f s)
    · intro x hx
      exact (hf s x hx).symm
  · intro s
    apply (existsUnique_divisorSection_of_cocycle D U (g s)).unique
    · exact hf (g s)
    · intro x hx
      exact (hg s x hx).symm

/-- At a point outside the support, the comparison preserves the stored value. -/
theorem divisorSectionsEquiv_apply (s : (line D).sectionsOn U) (x : U) (hx : D x.val = 0) :
    (divisorSectionsEquiv D U s).val x = s.val x := by
  exact (existsUnique_divisorSection_of_cocycle D U s).exists.choose_spec x hx

/-- The comparison commutes with restriction to an open subset. -/
theorem divisorSectionsEquiv_restrict {V : Opens B} (h : V ≤ U) (s : (line D).sectionsOn U) :
    (divisorSectionsEquiv D V ((line D).restrictSections h s)).val =
      (divisorSectionsEquiv D U s).val ∘ Opens.inclusion h := by
  let f : divisorSections (toWeil D) V :=
    ⟨(divisorSectionsEquiv D U s).val ∘ Opens.inclusion h,
      comp_inclusion_mem_divisorSections h (divisorSectionsEquiv D U s).property⟩
  have he : divisorSectionsEquiv D V ((line D).restrictSections h s) = f := by
    apply (existsUnique_divisorSection_of_cocycle D V ((line D).restrictSections h s)).unique
    · intro x hx
      exact divisorSectionsEquiv_apply D V _ x hx
    · intro x hx
      exact divisorSectionsEquiv_apply D U s (Opens.inclusion h x) hx
  exact congrArg Subtype.val he

/-- The divisor line sheaf is isomorphic to the sheaf of divisor sections. -/
@[expose] def divisorSheafIso : (line D).sheaf ≅ divisorSheaf (toWeil D) := by
  apply (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of B)) (ModuleCat ℂ)).preimageIso
  refine NatIso.ofComponents (fun U ↦
    ((divisorSectionsEquiv D U.unop).trans
      (divisorSheafSectionsEquiv (toWeil D) U.unop).symm).toModuleIso) ?_
  intro U V i
  ext s
  change (line D).sectionsOn U.unop at s
  simp only [ModuleCat.hom_comp]
  apply (divisorSheafSectionsEquiv (toWeil D) V.unop).injective
  apply Subtype.ext
  change (divisorSheafSectionsEquiv (toWeil D) V.unop
    ((divisorSheafSectionsEquiv (toWeil D) V.unop).symm
      (divisorSectionsEquiv D V.unop ((line D).restrictSections i.unop.le s)))).val =
    (divisorSheafSectionsEquiv (toWeil D) V.unop
      ((divisorSheaf (toWeil D)).obj.map i
        ((divisorSheafSectionsEquiv (toWeil D) U.unop).symm
          (divisorSectionsEquiv D U.unop s)))).val
  rw [LinearEquiv.apply_symm_apply]
  have hh := divisorSheafSectionsEquiv_map (toWeil D) i.unop
    ((divisorSheafSectionsEquiv (toWeil D) U.unop).symm (divisorSectionsEquiv D U.unop s))
  rw [LinearEquiv.apply_symm_apply] at hh
  exact (divisorSectionsEquiv_restrict D U.unop i.unop.le s).trans hh.symm

/-- On each open set, the sheaf isomorphism is the section comparison. -/
theorem divisorSheafIso_hom_app (s : (line D).sectionsOn U) :
    divisorSheafSectionsEquiv (toWeil D) U ((divisorSheafIso D).hom.hom.app (op U) s) =
      divisorSectionsEquiv D U s := by
  change divisorSheafSectionsEquiv (toWeil D) U
    ((((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of B)) (ModuleCat ℂ)).map
      (divisorSheafIso D).hom).app (op U)) s) = _
  simp only [divisorSheafIso, Functor.preimageIso_hom, Functor.map_preimage]
  change (divisorSheafSectionsEquiv (toWeil D) U)
    ((divisorSheafSectionsEquiv (toWeil D) U).symm (divisorSectionsEquiv D U s)) = _
  exact LinearEquiv.apply_symm_apply _ _

end ComplexGeometry.CurveDivisor
