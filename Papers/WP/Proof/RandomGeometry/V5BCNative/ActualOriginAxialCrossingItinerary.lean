import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialCrossingTransitions

/-! The finite ordered sequence of crossed physical sides of the
literal original cuff lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group

private theorem actual_origin_strict_order_finite_breaks (C : Set ℝ) (a b : ℝ)
    (hab : a < b) (hC : C.Finite) (hSub : C ⊆ Ioo a b) :
    ∃ (N : ℕ) (p : Fin (N+2) → ℝ), StrictMono p ∧ p 0 = a ∧ p (Fin.last (N+1)) = b ∧
      ∀ r ∈ Ioo a b, r ∈ C ↔ r ∈ range p := by
  classical
  let F := insert a (insert b hC.toFinset)
  have ha : a ∈ F := by simp [F]
  have hb : b ∈ F := by simp [F]
  have hMem (r : ℝ) : r ∈ F ↔ r = a ∨ r = b ∨ r ∈ C := by simp [F]
  have hTwo : 2 ≤ F.card := by
    have hInc : ({a,b} : Finset ℝ) ⊆ F := by simpa only [Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using And.intro ha hb
    have hLe := Finset.card_le_card hInc
    simpa only [Finset.card_pair hab.ne] using hLe
  let N := F.card-2
  have hCard : F.card = N+2 := by dsimp only [N]; omega
  let e := F.orderIsoOfFin hCard
  let p (j : Fin (N+2)) := (e j).val
  have hp : StrictMono p := fun _ _ h => e.strictMono h
  have hF₀ : p 0 = a := by
    let j := e.symm ⟨a,ha⟩
    have he : p j = a := congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)
    have hLow : p 0 ≤ a := he ▸ hp.monotone (Fin.zero_le j)
    have hpMem := (hMem (p 0)).mp (e 0).property
    rcases hpMem with h | h | h
    · exact h
    · rw [h] at hLow
      exact (hab.not_ge hLow).elim
    · exact ((hSub h).1.not_ge hLow).elim
  have hF₁ : p (Fin.last (N+1)) = b := by
    let j := e.symm ⟨b,hb⟩
    have he : p j = b := congrArg Subtype.val (e.apply_symm_apply ⟨b,hb⟩)
    have hHigh : b ≤ p (Fin.last (N+1)) := he ▸ hp.monotone (Fin.le_last j)
    have hpMem := (hMem (p (Fin.last (N+1)))).mp (e (Fin.last (N+1))).property
    rcases hpMem with h | h | h
    · rw [h] at hHigh
      exact (hab.not_ge hHigh).elim
    · exact h
    · exact ((hSub h).2.not_ge hHigh).elim
  refine ⟨N,p,hp,hF₀,hF₁,?_⟩
  intro r hr
  constructor
  · intro h
    let x : F := ⟨r,(hMem r).mpr (Or.inr (Or.inr h))⟩
    exact ⟨e.symm x,congrArg Subtype.val (e.apply_symm_apply x)⟩
  · rintro ⟨j,rfl⟩
    rcases (hMem (p j)).mp (e j).property with h | h | h
    · exact (hr.1.ne' h).elim
    · exact (hr.2.ne h).elim
    · exact h

/-- Every compact period of the actual original cuff gives the literal
finite ordered physical strip, including the original pairing between
successive triangle interiors. -/
theorem actual_origin_hyperbolic_period_crossing_itinerary
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (a : ℝ) :
    let B := conjugator (γ : SL(2, ℝ)) hγ
    let L := translationLength (γ : SL(2, ℝ))
    ∃ (N : ℕ) (p : Fin (N+2) → ℝ) (t : Fin (N+1) → ActualOriginLiftedFanCell S i),
      StrictMono p ∧ p 0 = a ∧ p (Fin.last (N+1)) = a+L ∧
      (∀ r ∈ Ioo a (a+L),
        (∃ s : ActualOriginLiftedDirectedSide S i, ActualOriginAxialSideCrosses S i B s r) ↔
          r ∈ range p) ∧
      (∀ j : Fin (N+1), ∀ r ∈ Ioo (p j.castSucc) (p j.succ),
        klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i (t j))) ∧
      ∀ j : Fin N, ActualOriginLiftedFanStep S i (t j.castSucc) (t j.succ) := by
  intro B L
  let b := a+L
  let C := {r ∈ Ioo a b | ∃ s : ActualOriginLiftedDirectedSide S i,
    ActualOriginAxialSideCrosses S i B s r}
  have hab : a < b := lt_add_of_pos_right _ (translationLength_pos (γ : SL(2, ℝ)) hγ)
  have hC : C.Finite := (actual_origin_hyperbolic_period_crossing_times_finite S i γ hγ a).subset
    (fun _ hr => ⟨Ioo_subset_Icc_self hr.1,hr.2⟩)
  obtain ⟨N,p,hp,hA,hB,hAll⟩ := actual_origin_strict_order_finite_breaks C a b hab hC
    (fun _ hr => hr.1)
  have hMem (r : ℝ) (hr : r ∈ Ioo a b) :
      (∃ s : ActualOriginLiftedDirectedSide S i, ActualOriginAxialSideCrosses S i B s r) ↔
        r ∈ range p := ⟨fun h => (hAll r hr).mp ⟨hr,h⟩,fun h => ((hAll r hr).mpr h).2⟩
  have hTile (j : Fin (N+1)) : ∃ t : ActualOriginLiftedFanCell S i,
      ∀ r ∈ Ioo (p j.castSucc) (p j.succ),
        klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i t) := by
    have hj : j.castSucc < j.succ := by simp [Fin.lt_def]
    apply (actual_origin_axial_strip_open_interval_unique_cell S i hf B _ _ (hp hj) ?_).exists
    intro r hr s hs
    have hLow : a ≤ p j.castSucc := hA ▸ hp.monotone (Fin.zero_le _)
    have hHigh : p j.succ ≤ b := hB ▸ hp.monotone (Fin.le_last _)
    have hRb : r ∈ Ioo a b := ⟨hLow.trans_lt hr.1,hr.2.trans_le hHigh⟩
    obtain ⟨k,hk⟩ := (hMem r hRb).mp ⟨s,hs⟩
    rw [←hk] at hr
    have h₁ := hp.lt_iff_lt.mp hr.1
    have h₂ := hp.lt_iff_lt.mp hr.2
    have hJ := h₁
    change j.val < k.val at hJ
    change k.val < j.val+1 at h₂
    omega
  choose t ht using hTile
  refine ⟨N,p,t,hp,hA,hB,hMem,ht,?_⟩
  intro j
  let x := j.castSucc.castSucc
  let y := j.castSucc.succ
  let z := j.succ.succ
  have hJ₁ : x < y := by dsimp only [x,y]; simp [Fin.lt_def]
  have hJ₂ : y < z := by dsimp only [y,z]; simp [Fin.lt_def]
  have hLow : a ≤ p x := hA ▸ hp.monotone (Fin.zero_le _)
  have hHigh : p z ≤ b := hB ▸ hp.monotone (Fin.le_last _)
  have hCut : p y ∈ Ioo a b := ⟨hLow.trans_lt (hp hJ₁),(hp hJ₂).trans_le hHigh⟩
  obtain ⟨s,hs⟩ := (hMem _ hCut).mpr ⟨y,rfl⟩
  have hMid : j.succ.castSucc = y := Fin.ext rfl
  have hRight := ht j.succ
  rw [hMid] at hRight
  exact actual_origin_axial_successive_crossing_is_physical_step S i B _ _ _ (hp hJ₁) (hp hJ₂)
    s hs (t j.castSucc) (t j.succ) (ht _) hRight

end WP.V5.Brownian.BC
