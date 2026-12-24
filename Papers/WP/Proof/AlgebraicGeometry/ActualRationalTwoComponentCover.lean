import Papers.WP.Proof.AlgebraicGeometry.ActualRationalSmoothSelectedCharts

/-! The selected charts give a finite open cover of the two-component model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.RationalGluing

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {n : ℕ} {A B C : Model n} {T S : Scheme.{0}}

open SelectedChart

theorem RepresentsTwo.toOpen (h : RepresentsTwo A) : OpenModel A := by
  intro T q D
  obtain ⟨P, e, ho, _⟩ := h q D
  exact ⟨P, e, ho⟩

theorem chart_iso (h : RepresentsTwo A) (hB : TwoComponents B.family)
    {P : Over (pullback A.ground B.ground)}
    (e : (actualStableChartComparison A.ground B.ground A.family B.family).obj.RepresentableBy P)
    [Mono (P.hom ≫ pullback.fst A.ground B.ground)] :
    IsIso (P.hom ≫ pullback.snd A.ground B.ground) := by
  let l := P.hom ≫ pullback.fst A.ground B.ground
  let r := P.hom ≫ pullback.snd A.ground B.ground
  obtain ⟨_, _, _, _, _, _, ht⟩ := h B.ground B.family
  obtain ⟨u, ⟨hu, ⟨m⟩⟩, _⟩ := ht.mp hB
  have h₁ : Same A B u (𝟙 _) :=
    ⟨hu.trans (Category.id_comp _).symm,
      ⟨inv m ≫ (cartesianStableFamilyIdentity.app B.family).inv⟩⟩
  obtain ⟨k, hk, hk'⟩ := (comparison_iff _ _ _ _ e u (𝟙 _)).mp ⟨h₁.comm, h₁.arrow⟩
  obtain ⟨ha, hb⟩ := (comparison_iff _ _ _ _ e l r).mpr
    ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  have h₂ : Same A B l r := ⟨ha, hb⟩
  have h₃ := h₁.pre r
  rw [Category.comp_id] at h₃
  have h₄ := OpenModel.unique (RepresentsTwo.toOpen h) _ _ (h₃.trans h₂.symm)
  change IsIso r
  exact ⟨k, (cancel_mono l).mp (by rw [Category.assoc, hk, h₄, Category.id_comp]), hk'⟩

theorem selected_cover (hn : 4 ≤ n) (h : RepresentsTwo A) :
    ∃ V : Scheme.OpenCover.{0} A.base, Finite V.I₀ ∧ ∀ i : V.I₀,
      CompactSpace (V.X i) ∧ SmoothOfRelativeDimension (n - 3) (V.f i ≫ A.ground) := by
  choose Y hy hc hd using fun i : Fin 4 ↪ Fin n => smooth_chart i
  choose Z hz using fun i => (hy i).represents (by omega) A.ground A.family
  let l (i : Fin 4 ↪ Fin n) := (Z i).hom ≫ pullback.fst A.ground (Y i).ground
  let r (i : Fin 4 ↪ Fin n) := (Z i).hom ≫ pullback.snd A.ground (Y i).ground
  have hc' : ∀ x : A.base, ∃ i y, l i y = x := by
    have hs := (two_iff (cartesianStableFamily A.family (𝟙 _)) hn).mp
      ((two_id hn _).mpr (RepresentsTwo.family hn h))
    have hu := (selected_iff_joint A.family (fun i => (Z i).left) l
      (fun i _ s => (hz i).2.2.2.2 s) (𝟙 _)).mp hs
    intro x
    exact Set.mem_iUnion.mp (hu ⟨x, rfl⟩)
  let V : A.base.OpenCover := .mkOfCovers (Fin 4 ↪ Fin n) (fun i => (Z i).left) l hc'
    (fun i => (hz i).2.1)
  refine ⟨V, inferInstanceAs (Finite (Fin 4 ↪ Fin n)), ?_⟩
  intro i
  have hp := (hz i).2.1
  have hY : TwoComponents (Y i).family := by
    apply (two_iff _ hn).mpr
    intro L _ _ y
    exact ⟨i, (hy i).stable L y⟩
  have hi : IsIso (r i) := chart_iso h hY (hz i).1.some
  have hw : l i ≫ A.ground = r i ≫ (Y i).ground := by
    simp only [l, r, Category.assoc, pullback.condition]
  have := hc i
  have := hd i
  refine ⟨QuasiCompact.compactSpace_of_compactSpace (r i), ?_⟩
  change SmoothOfRelativeDimension (n - 3) (l i ≫ A.ground)
  rw [hw]
  exact zero_add (n - 3) ▸ (inferInstanceAs
    (SmoothOfRelativeDimension (0 + (n - 3)) (r i ≫ (Y i).ground)))

end WP.AlgebraicGeometry.MarkedCurves.RationalGluing
