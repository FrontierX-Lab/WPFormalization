import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiGluedLinePullbackComposition

/-! Naturality of tuple restriction with respect to actual equality of
the open families and their transition sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι κ ν : Type} (O : ι → X.Opens)
  (u : ∀ i j, Γ(X, O i ⊓ O j))

/-- Keeping two successive subfamilies composes literally on the actual
compatible section tuples, even without a covering hypothesis. -/
theorem actualZariskiGluedLine_subcoverHom_comp (r : κ → ι) (s : ν → κ) :
    actualZariskiGluedLine_subcoverHom O u (r ∘ s) =
      actualZariskiGluedLine_subcoverHom O u r ≫
        actualZariskiGluedLine_subcoverHom (fun k => O (r k)) (fun k l => u (r k) (r l)) s :=
  rfl

section Congruence

variable {P : ι → X.Opens} (v : ∀ i j, Γ(X, P i ⊓ P j))
  (hO : ∀ i, O i = P i)
  (hu : ∀ i j, X.presheaf.map (homOfLE (inf_le_inf (hO i).ge (hO j).ge)).op (u i j) = v i j)

/-- Restricting the index family commutes with the isomorphism induced
by actual equality of the opens and transition sections. -/
theorem actualZariskiGluedLine_congr_subcoverHom (r : κ → ι) :
    actualZariskiGluedLine_subcoverHom O u r ≫
      (actualZariskiGluedLine_congr (fun k => O (r k)) (fun k l => u (r k) (r l))
        (fun k l => v (r k) (r l)) (fun k => hO (r k)) (fun k l => hu (r k) (r l))).hom =
      (actualZariskiGluedLine_congr O u v hO hu).hom ≫
        actualZariskiGluedLine_subcoverHom P v r := by
  have hP : O = P := funext hO
  subst P
  have hv : u = v := by
    funext i j
    have h := hu i j
    change X.presheaf.map ((𝟙 (O i ⊓ O j)).op) (u i j) = v i j at h
    simpa using h
  subst v
  change actualZariskiGluedLine_subcoverHom O u r ≫ 𝟙 _ =
    𝟙 _ ≫ actualZariskiGluedLine_subcoverHom O u r
  simp

end Congruence

private def selectCongr (r : κ → ι) {Q : κ → X.Opens} (w : ∀ i j, Γ(X, Q i ⊓ Q j))
    (hOpen : ∀ k, O (r k) = Q k)
    (hTransition : ∀ i j,
      X.presheaf.map (homOfLE (inf_le_inf (hOpen i).ge (hOpen j).ge)).op (u (r i) (r j)) =
        w i j) :
    actualZariskiGluedLine O u ⟶ actualZariskiGluedLine Q w :=
  actualZariskiGluedLine_subcoverHom O u r ≫
    (actualZariskiGluedLine_congr (fun k => O (r k)) (fun k l => u (r k) (r l))
      w hOpen hTransition).hom

private theorem selectCongr_eq {r s : κ → ι} (hr : r = s)
    {Q : κ → X.Opens} (w : ∀ i j, Γ(X, Q i ⊓ Q j))
    (hOr : ∀ k, O (r k) = Q k) (hOs : ∀ k, O (s k) = Q k)
    (hUr : ∀ i j, X.presheaf.map (homOfLE (inf_le_inf (hOr i).ge (hOr j).ge)).op
      (u (r i) (r j)) = w i j)
    (hUs : ∀ i j, X.presheaf.map (homOfLE (inf_le_inf (hOs i).ge (hOs j).ge)).op
      (u (s i) (s j)) = w i j) :
    selectCongr O u r w hOr hUr = selectCongr O u s w hOs hUs := by
  subst s
  rfl

section PullbackAlignment

variable {Y : Scheme.{0}} (f : Y ⟶ X) (r : κ → ι)
  (Q : κ → Y.Opens) (w : ∀ i j, Γ(Y, Q i ⊓ Q j))
  (hOpen : ∀ k, f ⁻¹ᵁ O (r k) = Q k)
  (hTransition : ∀ i j,
    Y.presheaf.map (homOfLE (inf_le_inf (hOpen i).ge (hOpen j).ge)).op
      (actualZariskiGluedLine_restrictTransition O u f (r i) (r j)) = w i j)

/-- Pullback followed by selecting and identifying the actual changed charts. -/
def actualZariskiGluedLine_pullbackAlignedHom :
    (Scheme.Modules.pullback f).obj (actualZariskiGluedLine O u) ⟶ actualZariskiGluedLine Q w :=
  actualZariskiGluedLine_pullbackHom O u f ≫
    selectCongr (fun i => f ⁻¹ᵁ O i) (actualZariskiGluedLine_restrictTransition O u f)
      r w hOpen hTransition

/-- The exact aligned pullback comparison commutes with a compatible
selection of original charts and changed charts. -/
theorem actualZariskiGluedLine_pullbackAlignedHom_subcover {μ : Type}
    (a : ν → ι) (b : μ → κ) (s : μ → ν) (hs : a ∘ s = r ∘ b)
    (hOpen' : ∀ m, f ⁻¹ᵁ O (a (s m)) = Q (b m))
    (hTransition' : ∀ i j,
      Y.presheaf.map (homOfLE (inf_le_inf (hOpen' i).ge (hOpen' j).ge)).op
        (actualZariskiGluedLine_restrictTransition O u f (a (s i)) (a (s j))) =
        w (b i) (b j)) :
    (Scheme.Modules.pullback f).map (actualZariskiGluedLine_subcoverHom O u a) ≫
      actualZariskiGluedLine_pullbackAlignedHom (fun n => O (a n)) (fun n m => u (a n) (a m))
        f s (fun m => Q (b m)) (fun i j => w (b i) (b j)) hOpen' hTransition' =
      actualZariskiGluedLine_pullbackAlignedHom O u f r Q w hOpen hTransition ≫
        actualZariskiGluedLine_subcoverHom Q w b := by
  let PO := fun i => f ⁻¹ᵁ O i
  let PU := actualZariskiGluedLine_restrictTransition O u f
  let d := actualZariskiGluedLine_pullbackHom O u f
  let d' := actualZariskiGluedLine_pullbackHom (fun n => O (a n)) (fun n m => u (a n) (a m)) f
  let ta := actualZariskiGluedLine_subcoverHom O u a
  let ta' := actualZariskiGluedLine_subcoverHom PO PU a
  let ts := actualZariskiGluedLine_subcoverHom (fun n => PO (a n)) (fun n m => PU (a n) (a m)) s
  let tr := actualZariskiGluedLine_subcoverHom PO PU r
  let tb := actualZariskiGluedLine_subcoverHom Q w b
  let tb' := actualZariskiGluedLine_subcoverHom (fun k => PO (r k)) (fun k l => PU (r k) (r l)) b
  let v := (actualZariskiGluedLine_congr (fun k => PO (r k)) (fun k l => PU (r k) (r l))
    w hOpen hTransition).hom
  let v₁ := (actualZariskiGluedLine_congr (fun m => PO (a (s m)))
    (fun i j => PU (a (s i)) (a (s j))) (fun m n => w (b m) (b n)) hOpen' hTransition').hom
  let v₂ := (actualZariskiGluedLine_congr (fun m => PO (r (b m)))
    (fun i j => PU (r (b i)) (r (b j))) (fun m n => w (b m) (b n))
    (fun m => hOpen (b m)) (fun i j => hTransition (b i) (b j))).hom
  change (Scheme.Modules.pullback f).map ta ≫ (d' ≫ ts ≫ v₁) = (d ≫ tr ≫ v) ≫ tb
  calc
    _ = ((Scheme.Modules.pullback f).map ta ≫ d') ≫ ts ≫ v₁ := by simp only [Category.assoc]
    _ = (d ≫ ta') ≫ ts ≫ v₁ := by
      rw [show (Scheme.Modules.pullback f).map ta ≫ d' = d ≫ ta' from
        actualZariskiGluedLine_pullbackHom_subcover O u f a]
    _ = d ≫ selectCongr PO PU (a ∘ s) (fun m n => w (b m) (b n)) hOpen' hTransition' := by
      rw [selectCongr, actualZariskiGluedLine_subcoverHom_comp]
      simp only [Category.assoc]
      rfl
    _ = d ≫ selectCongr PO PU (r ∘ b) (fun m n => w (b m) (b n))
        (fun m => hOpen (b m)) (fun i j => hTransition (b i) (b j)) := by
      rw [selectCongr_eq PO PU hs _ hOpen' _ hTransition' _]
    _ = d ≫ tr ≫ tb' ≫ v₂ := by
      rw [selectCongr, actualZariskiGluedLine_subcoverHom_comp]
      simp only [Category.assoc]
      rfl
    _ = _ := by
      have h : tb' ≫ v₂ = v ≫ tb :=
        actualZariskiGluedLine_congr_subcoverHom (fun k => PO (r k))
          (fun k l => PU (r k) (r l)) w hOpen hTransition b
      rw [h]
      simp only [Category.assoc]

end PullbackAlignment

section SelectComposition

variable (r : κ → ι) (s : ν → κ)
  {P : κ → X.Opens} (v : ∀ i j, Γ(X, P i ⊓ P j))
  {Q : ν → X.Opens} (w : ∀ i j, Γ(X, Q i ⊓ Q j))
  (hr : ∀ k, O (r k) = P k)
  (ur : ∀ i j, X.presheaf.map (homOfLE (inf_le_inf (hr i).ge (hr j).ge)).op
    (u (r i) (r j)) = v i j)
  (hs : ∀ l, P (s l) = Q l)
  (us : ∀ i j, X.presheaf.map (homOfLE (inf_le_inf (hs i).ge (hs j).ge)).op
    (v (s i) (s j)) = w i j)
  (hc : ∀ l, O (r (s l)) = Q l)
  (uc : ∀ i j, X.presheaf.map (homOfLE (inf_le_inf (hc i).ge (hc j).ge)).op
    (u (r (s i)) (r (s j))) = w i j)

private theorem selectCongr_comp :
    selectCongr O u r v hr ur ≫ selectCongr P v s w hs us =
      selectCongr O u (r ∘ s) w hc uc := by
  have hp : (fun k => O (r k)) = P := funext hr
  subst P
  have hv : (fun i j => u (r i) (r j)) = v := by
    funext i j
    have h := ur i j
    change X.presheaf.map ((𝟙 (O (r i) ⊓ O (r j))).op) (u (r i) (r j)) = v i j at h
    simpa using h
  subst v
  change (actualZariskiGluedLine_subcoverHom O u r ≫ 𝟙 _) ≫
      selectCongr (fun i => O (r i)) (fun i j => u (r i) (r j)) s w hs us =
    selectCongr O u (r ∘ s) w hc uc
  rw [Category.comp_id, selectCongr, selectCongr, actualZariskiGluedLine_subcoverHom_comp]
  exact (Category.assoc _ _ _).symm

end SelectComposition

section SelectPullback

variable {Y : Scheme.{0}} (f : Y ⟶ X) (r : κ → ι)
  {P : κ → X.Opens} (v : ∀ i j, Γ(X, P i ⊓ P j))
  (hr : ∀ k, O (r k) = P k)
  (ur : ∀ i j, X.presheaf.map (homOfLE (inf_le_inf (hr i).ge (hr j).ge)).op
    (u (r i) (r j)) = v i j)
  (hf : ∀ k, f ⁻¹ᵁ O (r k) = f ⁻¹ᵁ P k)
  (uf : ∀ i j, Y.presheaf.map (homOfLE (inf_le_inf (hf i).ge (hf j).ge)).op
    (actualZariskiGluedLine_restrictTransition O u f (r i) (r j)) =
      actualZariskiGluedLine_restrictTransition P v f i j)

private theorem pullbackHom_selectCongr :
    (Scheme.Modules.pullback f).map (selectCongr O u r v hr ur) ≫
        actualZariskiGluedLine_pullbackHom P v f =
      actualZariskiGluedLine_pullbackHom O u f ≫
        selectCongr (fun i => f ⁻¹ᵁ O i) (actualZariskiGluedLine_restrictTransition O u f) r
          (actualZariskiGluedLine_restrictTransition P v f) hf uf := by
  have hp : (fun k => O (r k)) = P := funext hr
  subst P
  have hv : (fun i j => u (r i) (r j)) = v := by
    funext i j
    have h := ur i j
    change X.presheaf.map ((𝟙 (O (r i) ⊓ O (r j))).op) (u (r i) (r j)) = v i j at h
    simpa using h
  subst v
  change (Scheme.Modules.pullback f).map (actualZariskiGluedLine_subcoverHom O u r ≫ 𝟙 _) ≫
      actualZariskiGluedLine_pullbackHom (fun i => O (r i)) (fun i j => u (r i) (r j)) f =
    actualZariskiGluedLine_pullbackHom O u f ≫
      (actualZariskiGluedLine_subcoverHom (fun i => f ⁻¹ᵁ O i)
        (actualZariskiGluedLine_restrictTransition O u f) r ≫ 𝟙 _)
  rw [Category.comp_id, Category.comp_id]
  exact actualZariskiGluedLine_pullbackHom_subcover O u f r

end SelectPullback

section AlignedComposition

variable {Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
  (r : κ → ι) (s : ν → κ)
  (P : κ → Y.Opens) (v : ∀ i j, Γ(Y, P i ⊓ P j))
  (Q : ν → Z.Opens) (w : ∀ i j, Γ(Z, Q i ⊓ Q j))
  (hr : ∀ k, f ⁻¹ᵁ O (r k) = P k)
  (ur : ∀ i j, Y.presheaf.map (homOfLE (inf_le_inf (hr i).ge (hr j).ge)).op
    (actualZariskiGluedLine_restrictTransition O u f (r i) (r j)) = v i j)
  (hs : ∀ l, g ⁻¹ᵁ P (s l) = Q l)
  (us : ∀ i j, Z.presheaf.map (homOfLE (inf_le_inf (hs i).ge (hs j).ge)).op
    (actualZariskiGluedLine_restrictTransition P v g (s i) (s j)) = w i j)
  (hc : ∀ l, (g ≫ f) ⁻¹ᵁ O (r (s l)) = Q l)
  (uc : ∀ i j, Z.presheaf.map (homOfLE (inf_le_inf (hc i).ge (hc j).ge)).op
    (actualZariskiGluedLine_restrictTransition O u (g ≫ f) (r (s i)) (r (s j))) = w i j)

set_option maxHeartbeats 550000 in
-- The three aligned families carry dependent sections over their actual preimage opens.
/-- Successive aligned pullback comparisons give the comparison along
the composite, including the selections and equalities of actual charts. -/
theorem actualZariskiGluedLine_pullbackAlignedHom_comp :
    actualZariskiGluedLine_pullbackAlignedHom O u (g ≫ f) (r ∘ s) Q w hc uc =
      (Scheme.Modules.pullbackComp g f).inv.app (actualZariskiGluedLine O u) ≫
        (Scheme.Modules.pullback g).map
          (actualZariskiGluedLine_pullbackAlignedHom O u f r P v hr ur) ≫
        actualZariskiGluedLine_pullbackAlignedHom P v g s Q w hs us := by
  let OF := fun i => f ⁻¹ᵁ O i
  let UF := actualZariskiGluedLine_restrictTransition O u f
  let OG := fun i => g ⁻¹ᵁ OF i
  let UG := actualZariskiGluedLine_restrictTransition OF UF g
  let PG := fun i => g ⁻¹ᵁ P i
  let VG := actualZariskiGluedLine_restrictTransition P v g
  have hrg (k : κ) : OG (r k) = PG k := congrArg (g ⁻¹ᵁ ·) (hr k)
  have urg (i j : κ) :
      Z.presheaf.map (homOfLE (inf_le_inf (hrg i).ge (hrg j).ge)).op (UG (r i) (r j)) =
        VG i j := by
    let h : P i ⊓ P j ≤ OF (r i) ⊓ OF (r j) := inf_le_inf (hr i).ge (hr j).ge
    have hNat := ConcreteCategory.congr_hom (g.naturality (homOfLE h).op) (UF (r i) (r j))
    change g.app (P i ⊓ P j) (Y.presheaf.map (homOfLE h).op (UF (r i) (r j))) =
      Z.presheaf.map (homOfLE (inf_le_inf (hrg i).ge (hrg j).ge)).op (UG (r i) (r j)) at hNat
    exact hNat.symm.trans (congrArg (g.app (P i ⊓ P j)) (ur i j))
  let d := actualZariskiGluedLine_pullbackHom O u (g ≫ f)
  let d₁ := actualZariskiGluedLine_pullbackHom O u f
  let d₂ := actualZariskiGluedLine_pullbackHom OF UF g
  let dP := actualZariskiGluedLine_pullbackHom P v g
  let t₁ := selectCongr OF UF r v hr ur
  let t₂ := selectCongr PG VG s w hs us
  let t₁g := selectCongr OG UG r VG hrg urg
  let t := selectCongr OG UG (r ∘ s) w hc uc
  let a := (Scheme.Modules.pullbackComp g f).inv.app (actualZariskiGluedLine O u)
  let G := Scheme.Modules.pullback g
  change d ≫ t = a ≫ G.map (d₁ ≫ t₁) ≫ dP ≫ t₂
  have hd : d = a ≫ G.map d₁ ≫ d₂ := actualZariskiGluedLine_pullbackHom_comp O u f g
  have ht : t₁g ≫ t₂ = t := selectCongr_comp OG UG r s VG w hrg urg hs us hc uc
  have hs' : G.map t₁ ≫ dP = d₂ ≫ t₁g := pullbackHom_selectCongr OF UF g r v hr ur hrg urg
  calc
    _ = a ≫ G.map d₁ ≫ (d₂ ≫ t₁g) ≫ t₂ := by
      rw [hd, ← ht]
      simp only [Category.assoc]
    _ = _ := by
      rw [← hs', G.map_comp]
      simp only [Category.assoc]

end AlignedComposition

end WP.AlgebraicGeometry
