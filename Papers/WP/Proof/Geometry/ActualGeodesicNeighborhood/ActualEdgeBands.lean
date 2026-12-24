import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.Specification
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Surgery
import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates

/-! Compact central edge parts of the original graph have arbitrarily small
actual Fermi bands. The arclength coordinate is the given edge parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Function Topology
open scoped UpperHalfPlane MatrixGroups
universe u v

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.FermiCollar

/-- Local injectivity and injectivity on a compact set extend to an open
neighborhood. The compact product separates every possible collision. -/
theorem exists_open_injOn_of_compact {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f)
    (hLocal : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f U)
    {K : Set X} (hK : IsCompact K) (hInj : InjOn f K) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ InjOn f U := by
  let V : Set (X × X) := {p | f p.1 = f p.2 → p.1 = p.2}
  have hV : IsOpen V := by
    apply isOpen_iff_forall_mem_open.mpr
    intro p hp
    rcases eq_or_ne p.1 p.2 with he | he
    · obtain ⟨U,hU,hpU,hUinj⟩ := hLocal p.1
      exact ⟨U ×ˢ U,fun _ h => hUinj h.1 h.2,hU.prod hU,⟨hpU,he ▸ hpU⟩⟩
    · let A : Set (X × X) := {q | f q.1 ≠ f q.2}
      have hA : IsOpen A := (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)).isOpen_compl
      exact ⟨A,fun _ h hEq => False.elim (h hEq),hA,fun h => he (hp h)⟩
  have hKV : K ×ˢ K ⊆ V := fun _ p => hInj p.1 p.2
  obtain ⟨U,W,hU,hW,hKU,hKW,hProd⟩ := generalized_tube_lemma hK hK hV hKV
  refine ⟨U ∩ W,hU.inter hW,fun _ h => ⟨hKU h,hKW h⟩,?_⟩
  intro x hx y hy he
  have h : (x,y) ∈ V := hProd ⟨hx.1,hy.2⟩
  exact h he

open WP.Geometry.HyperbolicModel.Axial

private theorem fermiPoint_zero_axis (t : ℝ) : fermiPoint 0 t = axis t := by
  apply UpperHalfPlane.ext_re_im <;> simp [fermiPoint,axis]

/-- A global actual transverse homeomorphism around a complete geodesic,
with its original signed physical parameter on the zero section. -/
theorem exists_original_fermi_band (γ : ℝ → ℍ) (hγ : Isometry γ) :
    ∃ F : (ℝ × ℝ) ≃ₜ ℍ, ∀ t, F (t, 0) = γ t := by
  obtain ⟨P,c,h | h⟩ := exists_axis_frame_of_isometry γ hγ
  · let F := (Homeomorph.prodComm ℝ ℝ).trans
      (((Homeomorph.refl ℝ).prodCongr (Homeomorph.addLeft c)).trans
        (fermiChart.symm.trans (Homeomorph.smul P)))
    refine ⟨F,fun t => ?_⟩
    change P • fermiPoint 0 (c+t) = γ t
    rw [fermiPoint_zero_axis,h t]
    rfl
  · let L := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft c)
    let F := (Homeomorph.prodComm ℝ ℝ).trans
      (((Homeomorph.refl ℝ).prodCongr L).trans
        (fermiChart.symm.trans (Homeomorph.smul P)))
    refine ⟨F,fun t => ?_⟩
    change P • fermiPoint 0 (c + -t) = γ t
    rw [fermiPoint_zero_axis,h t,sub_eq_add_neg]
    rfl

/-- A compact central part of an actual original projected edge has a
projection-injective open Fermi rectangle wholly inside any chosen ambient
open set containing that compact part. -/
theorem exists_original_compact_edge_band {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N)
    (e : N.Edge) (lo hi : ℝ) (hlo : N.start e < lo) (hhi : hi < N.finish e)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hSub : N.curve e '' Icc lo hi ⊆ U) :
    ∃ (F : (ℝ × ℝ) ≃ₜ ℍ) (A : Set ℝ) (ε : ℝ),
      (∀ t, OrbitSurface.projection Γ (F (t, 0)) = N.curve e t) ∧
      IsOpen A ∧ Icc lo hi ⊆ A ∧ 0 < ε ∧
      ((OrbitSurface.projection Γ) ∘ F) '' (A ×ˢ Ioo (-ε) ε) ⊆ U ∧
      InjOn ((OrbitSurface.projection Γ) ∘ F) (A ×ˢ Ioo (-ε) ε) := by
  obtain ⟨γ,hγ,hProj⟩ := hN e
  obtain ⟨F,hF⟩ := exists_original_fermi_band γ hγ
  let q : (ℝ × ℝ) → OrbitSurface Γ := OrbitSurface.projection Γ ∘ F
  have hq : Continuous q := (OrbitSurface.continuous_projection Γ).comp F.continuous
  have hZero (t : ℝ) : q (t,0) = N.curve e t := by
    change OrbitSurface.projection Γ (F (t,0)) = _
    rw [hF, hProj]
  have hLocal (x : ℝ × ℝ) : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ x ∈ V ∧ InjOn q V := by
    obtain ⟨r,hr,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ (F x)
    refine ⟨F ⁻¹' ball (F x) r,isOpen_ball.preimage F.continuous,mem_ball_self hr,?_⟩
    intro a ha b hb he
    have hEq : (fun z : ball (F x) r => OrbitSurface.projection Γ z.val) ⟨F a,ha⟩ =
        (fun z : ball (F x) r => OrbitSurface.projection Γ z.val) ⟨F b,hb⟩ := he
    exact F.injective (congrArg Subtype.val (hIso.injective hEq))
  let K : Set (ℝ × ℝ) := Icc lo hi ×ˢ ({0} : Set ℝ)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hKinj : InjOn q K := by
    rintro ⟨s,s'⟩ ⟨hs,hs'⟩ ⟨t,t'⟩ ⟨ht,ht'⟩ he
    have hS : s' = 0 := hs'
    have hT : t' = 0 := ht'
    subst s' t'
    refine Prod.ext ?_ rfl
    apply N.interval_injective e ⟨hlo.le.trans hs.1,hs.2.trans_lt hhi⟩
      ⟨hlo.le.trans ht.1,ht.2.trans_lt hhi⟩
    rw [←hZero,←hZero]
    exact he
  obtain ⟨V,hV,hKV,hVinj⟩ := exists_open_injOn_of_compact q hq hLocal hK hKinj
  let W := V ∩ q ⁻¹' U
  have hW : IsOpen W := hV.inter (hU.preimage hq)
  have hKW : K ⊆ W := by
    rintro ⟨t,r⟩ h
    have hr : r = 0 := h.2
    subst r
    exact ⟨hKV h,show q (t,0) ∈ U from hZero t ▸ hSub (mem_image_of_mem _ h.1)⟩
  obtain ⟨A,B,hA,hB,hKA,hKB,hAB⟩ :=
    generalized_tube_lemma isCompact_Icc (isCompact_singleton (x := (0 : ℝ))) hW hKW
  have h₀B : (0 : ℝ) ∈ B := hKB (mem_singleton 0)
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds h₀B)
  have hThin : Ioo (-ε) ε ⊆ B := by
    intro x hx
    apply hεB
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact hx
  have hFull : A ×ˢ Ioo (-ε) ε ⊆ W := fun _ h => hAB ⟨h.1,hThin h.2⟩
  refine ⟨F,A,ε,hZero,hA,hKA,hε,?_ ,hVinj.mono (hFull.trans inter_subset_left)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (hFull hx).2

end WP.V5.Stage1.GeodesicNeighborhood
