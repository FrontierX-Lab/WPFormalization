import Papers.WP.Proof.Local.GlobalPairWindows.WindowFactorial

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.GlobalPairWindows
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Stage1.TrueCutRecording WP.V5.WindowRecords WP.V5.BoundedCodes
variable (B : BorderedGeometry.{u,v}) (W : ℝ)

/-- ALL original finite ordered curve windows, with their actual order. -/
abbrev AllWindows := Σr : ℕ,Window B r W

/-- The literal actual physical curve catalogue of an original Window. -/
def windowCatalogueOf (s : AllWindows B W) : ShortCatalogue B W:=by
  refine ⟨windowCatalogue B s.2,?_,?_,?_⟩
  · intro gamma hm
    obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hm
    exact (B.curves.mem_short _ _).mpr (s.2.property.2.2.2 i)
  · intro gamma hm
    obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hm
    exact s.2.property.2.1 i
  · intro gamma hm delta hn hne
    obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hm
    obtain ⟨j,_hj,rfl⟩:=Finset.mem_image.mp hn
    exact s.2.property.2.2.1 i j (fun hij=>hne (congrArg s.2.val hij))

abbrev CatalogueFibre (F : ShortCatalogue B W) :=
  {s : AllWindows B W//windowCatalogueOf B W s=F}

/-- Exact source catalogue fibre before the arity equality is eliminated. -/
def catalogueFibreSigmaEquiv (F : ShortCatalogue B W) : CatalogueFibre B W F≃
    Σr : ℕ,{s : Window B r W//windowCatalogue B s=F.val}:=
  {toFun:=fun s=>⟨s.val.1,⟨s.val.2,congrArg Subtype.val s.property⟩⟩
   invFun:=fun s=>⟨⟨s.1,s.2.val⟩,Subtype.ext s.2.property⟩
   left_inv:=by rintro ⟨⟨r,s⟩,hs⟩;rfl
   right_inv:=by rintro ⟨r,s,hs⟩;rfl}

/-- Original injective edge tuples force their order to equal the actual
catalogue cardinality. No other arity is counted in the fibre. -/
def sigmaCatalogueFibreEquiv (F : ShortCatalogue B W) :
    (Σr : ℕ,{s : Window B r W//windowCatalogue B s=F.val})≃WindowsOverCatalogue B F:=
  {toFun:=by
     rintro ⟨r,s,hs⟩
     have hr : r=F.val.card:=(windowCatalogue_card B s).symm.trans (congrArg Finset.card hs)
     subst r
     exact ⟨s,hs⟩
   invFun:=fun s=>⟨F.val.card,s⟩
   left_inv:=by
     rintro ⟨r,s,hs⟩
     have hr : r=F.val.card:=(windowCatalogue_card B s).symm.trans (congrArg Finset.card hs)
     subst r
     rfl
   right_inv:=by intro s;rfl}

/-- ALL-order fibre count is EXACTLY the original r!, also for empty F. -/
theorem all_window_catalogue_fibre_card (F : ShortCatalogue B W) :
    Nat.card (CatalogueFibre B W F)=F.val.card.factorial:=by
  rw [Nat.card_congr ((catalogueFibreSigmaEquiv B W F).trans (sigmaCatalogueFibreEquiv B W F))]
  exact actual_window_catalogue_fibre_card B F rfl

end WP.V5.Stage1.GlobalPairWindows
