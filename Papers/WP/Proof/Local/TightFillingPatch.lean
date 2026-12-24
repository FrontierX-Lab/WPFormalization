import Papers.WP.Proof.Local.TightFillingPushout

/-! Glue across one puncture at a base point on the punctured disc. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.GenuineChildCut.TightFill
open Set _root_.Topology Hatcher.VanKampen FundamentalGroup

variable {X Y Z G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Group G]

def Kills (i : C(Y, X)) {x : Y} (f : FundamentalGroup Y x →* G) (V : Set X) : Prop :=
  ∀ (y : Y) (p : Path y x) (a : Path y y), (∀ t, i (a t) ∈ V) →
    f (shift p (Path.Homotopic.Quotient.mk a)) = 1

abbrev subMap (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

theorem lift_loop (i : C(Y, X)) (hi : IsEmbedding i) {y : Y}
    (a : Path (i y) (i y)) (h : ∀ t, a t ∈ range i) :
    ∃ b : Path y y, ∀ t, i (b t) = a t := by
  choose b hb using h
  have hc : Continuous b := hi.continuous_iff.mpr ((show i ∘ b = a from funext hb).symm ▸
    a.continuous)
  exact ⟨⟨⟨b,hc⟩, hi.injective ((hb _).trans a.source), hi.injective ((hb _).trans a.target)⟩, hb⟩

theorem overlap (U : Fin 2 → Set X) (i : C(Y, U 0)) (hi : IsEmbedding i)
    (hr : ∀ z : U 0, z.val ∈ U 1 → z ∈ range i) {y : Y}
    (hx : ∀ j, (i y).val ∈ U j)
    (a : OverlapGroup U (i y).val hx 0 1) :
    ∃ b : Path y y, (∀ t, (i (b t)).val ∈ U 1) ∧
      map i y (Path.Homotopic.Quotient.mk b) = binaryOverlapMaps U (i y).val hx 0 a := by
  induction a using Path.Homotopic.Quotient.ind with
  | _ a =>
    let j : (U 0 ∩ U 1 : Set X) → U 0 := fun z => ⟨z.val, z.property.1⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    let c : Path (i y) (i y) := a.map hj
    obtain ⟨b, hb⟩ := lift_loop i hi c (fun t => hr _ (a t).property.2)
    refine ⟨b, fun t => ?_, ?_⟩
    · rw [hb t]
      exact (a t).property.2
    apply congrArg Path.Homotopic.Quotient.mk
    exact Path.ext (funext hb)

theorem patch [PathConnectedSpace Y] (U : Fin 2 → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : univ ⊆ ⋃ i, U i)
    (hp : ∀ i, IsPathConnected (U i)) (ht : IsPathConnected (U 0 ∩ U 1))
    (i : C(Y, U 0)) (hi : IsEmbedding i) (hr : ∀ z : U 0, z.val ∈ U 1 → z ∈ range i)
    (x : Y) (f : FundamentalGroup Y x →* G)
    (hk : Kills ((subMap (U 0)).comp i) f (U 1))
    (g : FundamentalGroup (U 0) (i x) →* G) (h : ∀ a, g (map i x a) = f a) :
    ∃ F : FundamentalGroup X (i x).val →* G,
      ∀ a, F (map ((subMap (U 0)).comp i) x a) = f a := by
  obtain ⟨z, h₀, h₁⟩ := ht.nonempty
  obtain ⟨y, hy⟩ := hr ⟨z, h₀⟩ h₁
  have hx : ∀ j : Fin 2, (i y).val ∈ U j := by
    intro j
    rw [hy]
    fin_cases j
    · exact h₀
    · exact h₁
  let p := PathConnectedSpace.somePath y x
  let q := p.map i.continuous
  let r := q.map (subMap (U 0)).continuous
  let s := g.comp (shift q).toMonoidHom
  have hs : ∀ a, s (binaryOverlapMaps U (i y).val hx 0 a) = 1 := by
    intro a
    obtain ⟨b, hb, he⟩ := overlap U i hi hr hx a
    rw [← he]
    change g (shift (p.map i.continuous) _) = 1
    rw [← map_shift, h]
    exact hk y p b hb
  obtain ⟨F, hF⟩ := binary U _ ho hc hp ht hx s hs
  refine ⟨F.comp (shift r).symm.toMonoidHom, fun a => ?_⟩
  change F ((shift (q.map (subMap (U 0)).continuous)).symm _) = _
  rw [← map_comp i (subMap (U 0)), ← shift_cancel]
  exact (hF ((shift q).symm (map i x a))).trans
    ((congrArg g ((shift q).apply_symm_apply (map i x a))).trans (h a))

end WP.V5.GenuineChildCut.TightFill
