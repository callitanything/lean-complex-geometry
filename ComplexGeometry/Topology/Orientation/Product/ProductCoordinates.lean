module

public import ComplexGeometry.Topology.Cohomology.Support.SupportedPoint
public import ComplexGeometry.Topology.Cohomology.Support.SupportedCup

/-!
# Relative cup products in two local coordinates
-/

public section

open CategoryTheory TauCeti Set
open scoped MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.Singular.Supported

variable {X E F : Type} [TopologicalSpace X] [TopologicalSpace E] [T1Space E]
  [TopologicalSpace F] [T1Space F] {M N L : ModuleCat.{0} ℤ} {p q n : ℕ}
  (μ : M ⊗ N ⟶ L) (hpq : p + q = n)
  {x : X} {S T : Set X} {e : E} {d : F}

omit [TopologicalSpace E] [TopologicalSpace F] [T1Space E] [T1Space F] in
theorem pair_compl_subset (e : E) (d : F) :
    ({(e,d)} : Set (E × F))ᶜ ⊆ Prod.fst ⁻¹' {e}ᶜ ∪ Prod.snd ⁻¹' {d}ᶜ := by
  rintro ⟨y,z⟩ h
  by_cases hy : y = e
  · exact Or.inr (fun hz ↦ h (Prod.ext hy hz))
  · exact Or.inl hy

theorem localEval_cup_of_pair {Y : Type} [TopologicalSpace Y] {y : Y} (hS : IsClosed S) (hT : IsClosed T)
    (h : S ∩ T ⊆ {x}) (j : C(Y,X)) (hj : j ⁻¹' {x} ⊆ {y})
    (o : LocalOrientation X x n) (o' : LocalOrientation Y y n)
    (hoj : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j hj n o'.val = o.val)
    (w : LocalOrientation (E × F) (e,d) n)
    (f : C(Y,E)) (g : C(Y,F)) (hf : MapsTo f (j ⁻¹' S)ᶜ {e}ᶜ)
    (hg : MapsTo g (j ⁻¹' T)ᶜ {d}ᶜ)
    (hfg : (f.prodMk g) ⁻¹' {(e,d)} ⊆ {y})
    (ho : localHomologyMap (S := ({y} : Set Y)) (T := {(e,d)})
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.prodMk g) hfg n
      o'.val = w.val)
    (a : Supported S M p) (b : Supported T N q)
    (u : Supported {e} M p) (v : Supported {d} N q)
    (ha : pullback j (A := j ⁻¹' S) (fun _ h ↦ h) a = pullback f hf u)
    (hb : pullback j (A := j ⁻¹' T) (fun _ h ↦ h) b = pullback g hg v) :
    localEval o (cup μ hpq hS hT h a b) =
      localEval w (TopCat.singularRelativeCupPullback ℤ
        (ModuleCat.uliftTensorSelfIso ℤ).inv μ
        (TopCat.ofHom (ContinuousMap.fst : C(E × F,E)))
        (TopCat.ofHom (ContinuousMap.snd : C(E × F,F)))
        isOpen_compl_singleton isOpen_compl_singleton
        (Z := {(e,d)}ᶜ) (pair_compl_subset e d) p q n hpq u v) := by
  have h' : j ⁻¹' S ∩ j ⁻¹' T ⊆ ({y} : Set Y) :=
    fun _ hy ↦ hj (h hy)
  have h'' : ({y} : Set Y)ᶜ ⊆ f ⁻¹' {e}ᶜ ∪ g ⁻¹' {d}ᶜ :=
    fun z hy ↦ pair_compl_subset e d (show f.prodMk g z ∈ ({(e,d)} : Set (E × F))ᶜ from
      fun hzero ↦ hy (hfg hzero))
  rw [← localEval_pullback j hj o o' hoj, ← localEval_pullback (f.prodMk g) hfg w o' ho]
  apply congrArg (localEval _)
  refine (pullback_cup μ hpq hS hT h j
    (hS.preimage j.continuous) (hT.preimage j.continuous)
    h' (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h h' ↦ h (hj h')) a b).trans ?_
  change cup μ hpq _ _ h' (pullback j (A := j ⁻¹' S) (fun _ h ↦ h) a) (pullback j (A := j ⁻¹' T) (fun _ h ↦ h) b) = _
  rw [ha, hb]
  refine (TopCat.singularRelativeCupPullback_singularCohomologyMap ℤ
    (ModuleCat.uliftTensorSelfIso ℤ).inv μ (𝟙 (TopCat.of Y)) (𝟙 (TopCat.of Y))
    (TopCat.ofHom f) (TopCat.ofHom g) isOpen_compl_singleton isOpen_compl_singleton
    (hS.preimage j.continuous).isOpen_compl (hT.preimage j.continuous).isOpen_compl
    hf hg (Z := {y}ᶜ) (compl_subset h') h'' p q n hpq u v).trans ?_
  exact (TopCat.singularCohomologyMap_singularRelativeCupPullback ℤ
    (ModuleCat.uliftTensorSelfIso ℤ).inv μ (TopCat.ofHom (ContinuousMap.fst : C(E × F,E)))
    (TopCat.ofHom (ContinuousMap.snd : C(E × F,F))) isOpen_compl_singleton isOpen_compl_singleton
    (Z := {(e,d)}ᶜ) (pair_compl_subset e d) (TopCat.ofHom (f.prodMk g))
    (Z' := {y}ᶜ) (fun _ hy h0 ↦ hy (hfg h0)) h'' p q n hpq u v).symm

end ComplexGeometry.Singular.Supported
