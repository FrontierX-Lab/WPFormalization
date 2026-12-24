import Papers.WP.Proof.Local.NativeRootBudget.Source
import Papers.WP.Proof.Critical.TrueCutRecording.Window
import Mathlib.Data.Fintype.Perm

/-! Actual edge enumerations of the ORIGINAL geometric Window. The r!
count is a proved fibre count; no enumeration count is stored as input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.WindowRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.Stage1.TrueCutRecording WP.V5.BoundedCodes
variable (B:BorderedGeometry.{u,v}) {r:ℕ} {W:ℝ}

/-- Deduplication of actual individually labelled physical curves. -/
def windowCatalogue (s:Window B r W) : Finset B.curves.Primitive := Finset.univ.image s.val

@[simp] theorem windowCatalogue_card (s:Window B r W) : (windowCatalogue B s).card=r := by
  rw [windowCatalogue,Finset.card_image_of_injective _ s.property.1,Finset.card_fin]

def windowEnumeration (s:Window B r W) : Fin r≃windowCatalogue B s :=
  Equiv.ofBijective (fun i=>⟨s.val i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩) (by
    constructor
    · intro i j he;exact s.property.1 (congrArg Subtype.val he)
    · rintro ⟨c,hc⟩
      obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hc
      exact ⟨i,Subtype.ext hi⟩)

/-- Every bijective labelling of a true short simple/disjoint physical
catalogue is an actual original Window, including r=0. -/
def catalogueWindow (F:ShortCatalogue B W) (e:Fin r≃F.val) : Window B r W :=
  ⟨fun i=>(e i).val,by
    refine ⟨?_,?_,?_,?_⟩
    · intro i j he;exact e.injective (Subtype.ext he)
    · intro i;exact F.property.2.1 _ (e i).property
    · intro i j hij
      exact F.property.2.2 _ (e i).property _ (e j).property
        (fun he=>hij (e.injective (Subtype.ext he)))
    · intro i
      exact (B.curves.mem_short _ _).mp (F.property.1 (e i).property)⟩

@[simp] theorem catalogueWindow_catalogue (F:ShortCatalogue B W) (e:Fin r≃F.val) :
    windowCatalogue B (catalogueWindow B F e)=F.val := by
  ext c
  constructor
  · intro hc
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hc
    exact hi ▸ (e i).property
  · intro hc
    refine Finset.mem_image.mpr ⟨e.symm ⟨c,hc⟩,Finset.mem_univ _,?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨c,hc⟩)

theorem catalogueWindow_injective (F:ShortCatalogue B W) :
    Function.Injective (catalogueWindow B (r:=r) F) := by
  intro e d h
  apply Equiv.ext
  intro i
  apply Subtype.ext
  exact congrFun (congrArg Subtype.val h) i

/-- Exact equality-of-catalogue fibre, not a range definition of a record. -/
def catalogueWindowEquiv (F:ShortCatalogue B W) :
    (Fin r≃F.val) ≃ {s:Window B r W // windowCatalogue B s=F.val} :=
  Equiv.ofBijective (fun e=>⟨catalogueWindow B F e,catalogueWindow_catalogue B F e⟩) (by
    constructor
    · intro e d he
      exact catalogueWindow_injective B F (congrArg Subtype.val he)
    · rintro ⟨s,hs⟩
      let e:Fin r≃F.val:=(windowEnumeration B s).trans (Equiv.subtypeEquivRight (fun c=>show c∈windowCatalogue B s↔c∈F.val from hs ▸ Iff.rfl))
      refine ⟨e,Subtype.ext ?_⟩
      apply Subtype.ext
      funext i
      rfl)

/-- The actual original Window fibre has EXACTLY r! members whenever the
physical catalogue has r distinct edges. No loop-side or vertex symmetry
has been divided out at this stage. -/
theorem actual_window_catalogue_fibre_card (F:ShortCatalogue B W) (hF:F.val.card=r) :
    Nat.card {s:Window B r W // windowCatalogue B s=F.val}=r.factorial := by
  rw [←Nat.card_congr (catalogueWindowEquiv B F)]
  let e:Fin r≃F.val:=(F.val.equivFinOfCardEq hF).symm
  have he:Nonempty (Fin r≃F.val):=⟨e⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_equiv e]
  simp

end WP.V5.WindowRecords
