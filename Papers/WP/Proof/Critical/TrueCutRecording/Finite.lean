import Papers.WP.Proof.Critical.TrueCutRecording.Window

/-! A finite code for the genuine geometric pool, before integration. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators ENNReal
universe u v
namespace WP.V5.Stage1.TrueCutRecording
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicCusps WP.Critical
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) {n r : ℕ}
  (β : Fin n ≃ ParabolicCuspClass l.group) (W C : ℝ)

instance windowFinite : Finite (Window B r W) := by
  let f : Window B r W → (Fin r → ↥(B.curves.short W)) :=
    fun σ i => ⟨σ.val i,(B.curves.mem_short _ _).mpr (σ.property.2.2.2 i)⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun h i)))

instance windowFintype : Fintype (Window B r W) := Fintype.ofFinite _

/-- The component code uses actual cut connectivity, not a supplied bound. -/
def recordCode (a : Record B hc l β r W C) :
    (Fin r → ↥(B.curves.short W)) × Fin (r+1) :=
  (fun i => ⟨a.1.val i,(B.curves.mem_short _ _).mpr (a.1.property.2.2.2 i)⟩,
    ⟨a.2.val.val,lt_of_lt_of_le a.2.val.isLt
      (WP.V5.Stage1.CarrierCut.connected_components_le (descriptor B hc l β a.1)
        (descriptor_connected B hc l β a.1))⟩)

theorem recordCode_injective : Function.Injective (recordCode B hc l β W C (r:=r)) := by
  rintro ⟨σ,c⟩ ⟨τ,d⟩ he
  have hστ : σ=τ := Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun (congrArg Prod.fst he) i))
  subst τ
  have hn : c.val.val=d.val.val :=
    congrArg (fun q : Fin (r+1) => q.val) (congrArg Prod.snd he)
  have hcd : c=d := Subtype.ext (Fin.ext hn)
  subst d
  rfl

instance recordFinite : Finite (Record B hc l β r W C) :=
  Finite.of_injective (recordCode B hc l β W C) (recordCode_injective B hc l β W C)

instance recordFintype : Fintype (Record B hc l β r W C) := Fintype.ofFinite _

instance poolFintype (K : ℕ) : Fintype (Pool B hc l β K W C) :=
  inferInstanceAs (Fintype (Sigma _))

theorem record_card_le : Fintype.card (Record B hc l β r W C) ≤
    (B.curves.short W).card^r*(r+1) := by
  have h:=Fintype.card_le_of_injective (recordCode B hc l β W C (r:=r))
    (recordCode_injective B hc l β W C (r:=r))
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using h

theorem pool_card_le (K : ℕ) : Fintype.card (Pool B hc l β K W C) ≤
    ∑r : PositiveCutSize K,(B.curves.short W).card^r.val.val*(r.val.val+1) := by
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum fun r _ => record_card_le B hc l β W C

def poolCount (K : ℕ) : ℝ≥0∞ := Fintype.card (Pool B hc l β K W C)

theorem poolCount_ne_top (K : ℕ) : poolCount B hc l β W C K≠⊤ := by
  simp only [poolCount,ne_eq,ENNReal.natCast_ne_top,not_false_eq_true]

end WP.V5.Stage1.TrueCutRecording
