import Papers.WP.Proof.Local.FullTwoCarrierMatching.AllCodes

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.JointMatching
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)

/-- The SAME full pattern inventory, with its actual nonempty-exterior
normal matching or actual empty-exterior two-root matching. The branch
proof is subsingleton; it adds neither multiplicity nor a statistical field. -/
def FullMatching (p:FullSlotPattern (k1+k2)):Type:=
  (Σb:PLift p.blocks.Nonempty,NormalMatching D c d (p.exterior b.down))⊕
    (Σb:PLift (p.blocks=∅),EmptyMatching D c d p b.down)

def fullCodeToAll:(Σp:FullSlotPattern (k1+k2),FullMatching D c d p)→
    AllJointCode (k1:=k1) (k2:=k2) D c d
  | ⟨p,Sum.inl ⟨b,M⟩⟩=>Sum.inl ⟨p.exterior b.down,M⟩
  | ⟨p,Sum.inr ⟨b,M⟩⟩=>Sum.inr ⟨⟨p,b.down⟩,M⟩

def fullCodeFromAll:AllJointCode (k1:=k1) (k2:=k2) D c d→
    (Σp:FullSlotPattern (k1+k2),FullMatching D c d p)
  | Sum.inl ⟨p,M⟩=>⟨FullSlotPattern.ofExterior p,Sum.inl ⟨⟨p.hasExterior⟩,M⟩⟩
  | Sum.inr ⟨⟨p,hp⟩,M⟩=>⟨p,Sum.inr ⟨⟨hp⟩,M⟩⟩

/-- Exact reindexing of the FULL original inventory, including b=0. -/
def fullCodeAllEquiv:
    (Σp:FullSlotPattern (k1+k2),FullMatching D c d p)≃
      AllJointCode (k1:=k1) (k2:=k2) D c d where
  toFun:=fullCodeToAll D c d
  invFun:=fullCodeFromAll D c d
  left_inv:=by
    rintro ⟨p,(⟨⟨hb⟩,M⟩|⟨⟨hb⟩,M⟩)⟩
    · cases p
      rfl
    · rfl
  right_inv:=by
    rintro (⟨p,M⟩|⟨⟨p,hp⟩,M⟩)
    · cases p
      rfl
    · rfl

/-- Complete original two-root labels versus all full-pattern/genus/cusp/
physical-edge matching data, with no large-genus or exterior restriction. -/
def fullPatternMatchingEquiv (hcd:c≠d)
    (hCover:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c∨D.edgeVertex (e,b)=d)
    (hc:D.ConnectedWithin Finset.univ):
    (Σp:FullSlotPattern (k1+k2),FullMatching D c d p)≃
      ((Fin k1≃CarrierSide D c)×(Fin k2≃CarrierSide D d)):=
  (fullCodeAllEquiv D c d).trans (allCompleteMatchingEquiv D c d hcd hCover hc)

end WP.V5.Stage1.FullJointMatching
