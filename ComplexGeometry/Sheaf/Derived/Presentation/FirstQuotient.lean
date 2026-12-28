module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstPresentation

/-!
# The quotient of the pushed first syzygy by the local boundaries
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

namespace DirectImage

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  {G : C ⥤ D} [G.Additive] {T R : ShortComplex C}

structure FirstQuotient (G : C ⥤ D) (T : ShortComplex C) where
  obj : D
  π : G.obj T.X₃ ⟶ obj
  zero : G.map T.g ≫ π = 0
  epi : Epi π
  exact : (ShortComplex.mk _ _ zero).Exact

namespace FirstQuotient

attribute [local instance] epi

variable (q : FirstQuotient G T) (r : FirstQuotient G R) (u : T ⟶ R)

omit [G.Additive] in
theorem comp_zero :
    G.map T.g ≫ G.map u.τ₃ ≫ r.π = 0 := by
  rw [← Category.assoc, ← G.map_comp, ← u.comm₂₃, G.map_comp, Category.assoc, r.zero, CategoryTheory.Limits.comp_zero]

def map : q.obj ⟶ r.obj :=
  q.exact.desc (G.map u.τ₃ ≫ r.π) (comp_zero r u)

omit [G.Additive] in
theorem π_map : q.π ≫ map q r u = G.map u.τ₃ ≫ r.π := by
  exact q.exact.g_desc _ _

variable [HasInjectiveResolutions C] [PreservesFiniteLimits G] {F : C}

/-- The canonical quotient associated to the chosen injective resolution. -/
def derived (J : InjectiveResolution F) (A : C ⥤ D) [A.Additive] [PreservesFiniteLimits A] :
    FirstQuotient A (firstSyzygyRow J) where
  obj := (A.rightDerived 1).obj F
  π := firstProjection J A
  zero := firstProjection_zero J A
  epi := firstProjection_epi J A
  exact := firstProjection_exact J A

end FirstQuotient

end DirectImage

end ComplexGeometry
