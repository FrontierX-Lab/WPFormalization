import Papers.WP.Proof.Local.CuspLabels.Embeddings

/-! The complete genuine peripheral system of the SAME actual component
subgroup, enumerated by its actual subset of ORIGINAL ambient cusp labels.
All existence, primitivity, distinctness and completeness are conclusions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.CuspLabels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.FN WP.V5.Local.CosetUnfolding

lemma conjugate_zpow {G : Type*} [Group G] (g b : G) (k : ℤ) :
    (g*b*g⁻¹)^k = g*b^k*g⁻¹ := (map_zpow (MulAut.conj g) b k).symm

/-- No numerical cusp allocation is assumed. Its index type is the literal
subset of original labels determined by actual fixed cut vertices. -/
theorem exists_component_peripheral (Gamma : SurfaceGroup) {m n : ℕ}
    (cut : Fin m → PSLAxis Gamma) (hs : IsSimpleCut Gamma cut)
    (P : PeripheralSystem Gamma n) (c : Vertex Gamma cut) :
    ∃ Q : PeripheralSystem (subgroupSurface Gamma (componentStabilizer Gamma cut c))
        (cuspCount Gamma cut P c),
      ∀ i, ∃ g : Deck Gamma,
        (Q.generator i : PSL2) = (g : PSL2)*(P.generator (cuspIndex Gamma cut P c i).val : PSL2)*(g : PSL2)⁻¹ := by
  let H := componentStabilizer Gamma cut c
  let Delta := subgroupSurface Gamma H
  let e := cuspIndex Gamma cut P c
  have hChoice : ∀ i : Fin (cuspCount Gamma cut P c),
      ∃ g : Deck Gamma, g*(P.generator (e i).val)*g⁻¹ ∈ H := by
    intro i
    exact (label_assigned_iff Gamma cut P hs c (e i).val).mp (e i).property
  choose g hg using hChoice
  let r : Fin (cuspCount Gamma cut P c) → Deck Gamma := fun i => g i * (P.generator (e i).val) * (g i)⁻¹
  have hr (i) : r i ∈ H := hg i
  let q : Fin (cuspCount Gamma cut P c) → Deck Delta := fun i => intoSubgroup Gamma H (r i) (hr i)
  have hPrim (i) : IsPrimitiveDeck Gamma (r i) :=
    WP.V5.Local.RootClosed.primitive_map (MulAut.conj (g i)) (P.generator (e i).val) (P.primitive _)
  have hPara (i) : IsParabolicPSL (r i : PSL2) := by
    apply (P.complete (r i)).mpr
    exact ⟨(e i).val,g i,1,by norm_num,by simp only [r,zpow_one]⟩
  have hDistinct : ∀ i j, i ≠ j → ¬∃ b : Deck Delta, q j = b*q i*b⁻¹ ∨ q j = b*(q i)⁻¹*b⁻¹ := by
    intro i j hij
    rintro ⟨b,hb⟩
    have hne : (e i).val ≠ (e j).val := by
      intro he
      exact hij (e.injective (Subtype.ext he))
    apply P.distinct _ _ hne
    let a := ambientDeck Gamma H b
    let w := (g j)⁻¹*a*g i
    refine ⟨w,?_⟩
    rcases hb with hb | hb
    · have he : r j = a*r i*a⁻¹ := congrArg (ambientDeck Gamma H) hb
      left
      calc
        P.generator (e j).val = (g j)⁻¹*r j*g j := by dsimp only [r]; group
        _ = (g j)⁻¹*(a*r i*a⁻¹)*g j := congrArg (fun x => (g j)⁻¹*x*g j) he
        _ = w*(P.generator (e i).val)*w⁻¹ := by dsimp only [w,r]; group
    · have he : r j = a*(r i)⁻¹*a⁻¹ := congrArg (ambientDeck Gamma H) hb
      right
      calc
        P.generator (e j).val = (g j)⁻¹*r j*g j := by dsimp only [r]; group
        _ = (g j)⁻¹*(a*(r i)⁻¹*a⁻¹)*g j := congrArg (fun x => (g j)⁻¹*x*g j) he
        _ = w*(P.generator (e i).val)⁻¹*w⁻¹ := by dsimp only [w,r]; group
  have hComplete : ∀ b : Deck Delta, IsParabolicPSL (b : PSL2) ↔
      ∃ (i : Fin (cuspCount Gamma cut P c)) (a : Deck Delta) (k : ℤ),
        k ≠ 0 ∧ b = a*(q i)^k*a⁻¹ := by
    intro b
    let bG := ambientDeck Gamma H b
    constructor
    · intro hb
      obtain ⟨j,d,k,hk,hbd⟩ := (P.complete bG).mp hb
      let root := d*(P.generator j)*d⁻¹
      have hPow : root^k = bG := by rw [conjugate_zpow]; exact hbd.symm
      have hRoot : root ∈ H := mem_of_zpow_mem H
        (WP.V5.Local.RootClosed.componentStabilizer_root_closed Gamma cut hs c)
        root k hk (hPow.symm ▸ ambientDeck_mem Gamma H b)
      have hj : downstairsComponent Gamma cut (cuspVertex Gamma cut P j) = downstairsComponent Gamma cut c :=
        (label_assigned_iff Gamma cut P hs c j).mpr ⟨d,hRoot⟩
      let i := e.symm ⟨j,hj⟩
      have heJ : (e i).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)
      let w := d*(g i)⁻¹
      have hConj : root = w*r i*w⁻¹ := by
        dsimp only [r,w,root]
        rw [heJ]
        group
      have hw : w ∈ H := nonaxial_conjugator_mem Gamma cut hs c (r i) root w
        (hPrim i) (parabolic_not_axial (hPara i)) (hr i) hRoot (Or.inl hConj)
      let a : Deck Delta := intoSubgroup Gamma H w hw
      refine ⟨i,a,k,hk,?_⟩
      have he : bG = w*(r i)^k*w⁻¹ := by
        calc
          bG = root^k := hPow.symm
          _ = (w*r i*w⁻¹)^k := congrArg (fun x : Deck Gamma => x^k) hConj
          _ = _ := conjugate_zpow _ _ _
      exact Subtype.ext (congrArg (fun x : Deck Gamma => (x : PSL2)) he)
    · rintro ⟨i,a,k,hk,hb⟩
      apply (P.complete bG).mpr
      let aG := ambientDeck Gamma H a
      refine ⟨(e i).val,aG*g i,k,hk,?_⟩
      have he : bG = aG*(r i)^k*aG⁻¹ := congrArg (ambientDeck Gamma H) hb
      calc
        bG = aG*(r i)^k*aG⁻¹ := he
        _ = (aG*g i)*(P.generator (e i).val)^k*(aG*g i)⁻¹ := by
          dsimp only [r]
          rw [conjugate_zpow]
          group
  let Q : PeripheralSystem Delta (cuspCount Gamma cut P c) :=
    { generator := q
      parabolic := hPara
      primitive := fun i => primitive_intoSubgroup Gamma H (r i) (hr i) (hPrim i)
      distinct := hDistinct
      complete := hComplete }
  refine ⟨Q,?_⟩
  intro i
  exact ⟨g i,rfl⟩

end WP.V5.Local.CuspLabels
