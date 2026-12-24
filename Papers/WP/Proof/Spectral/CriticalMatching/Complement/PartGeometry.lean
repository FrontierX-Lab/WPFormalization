import Papers.WP.Proof.Spectral.V5UnboundedSpectrum

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalComplement
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving.PartialSpectral
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (A : H →ₗ.[ℂ] H) (V : Submodule ℂ H)

theorem part_graph_iff (x y : V) :
    (x,y) ∈ (part A V).graph ↔ ((x : H),(y : H)) ∈ A.graph := by
  change (x,y) ∈ (operatorFromGraph (partGraph A V) (partGraph_singleValued A V)).graph ↔ _
  rw [operatorFromGraph_graph]
  rfl

theorem part_domain_iff (x : V) :
    x ∈ (part A V).domain ↔ ∃ hx : (x : H) ∈ A.domain, A ⟨x,hx⟩ ∈ V := by
  constructor
  · intro hx
    have hg := (part_graph_iff A V x ((part A V) ⟨x,hx⟩)).mp ((part A V).mem_graph ⟨x,hx⟩)
    obtain ⟨w,hw,hAw⟩ := (LinearPMap.mem_graph_iff A).mp hg
    have hw' : (w : H) = x := hw
    have hd : (x : H) ∈ A.domain := hw' ▸ w.property
    refine ⟨hd,?_⟩
    have he : w = ⟨x,hd⟩ := Subtype.ext hw
    rw [he] at hAw
    rw [hAw]
    exact ((part A V) ⟨x,hx⟩).property
  · rintro ⟨hx,hAx⟩
    have hg : (x,⟨A ⟨x,hx⟩,hAx⟩) ∈ (part A V).graph :=
      (part_graph_iff A V _ _).mpr (A.mem_graph ⟨x,hx⟩)
    obtain ⟨w,hw,_⟩ := (LinearPMap.mem_graph_iff (part A V)).mp hg
    have hw' : (w : V) = x := hw
    exact hw' ▸ w.property

theorem part_domain_mem_ambient (x : (part A V).domain) :
    ((x : V) : H) ∈ A.domain := ((part_domain_iff A V x).mp x.property).choose

theorem part_apply_coe (x : (part A V).domain) :
    ((part A V) x : H) = A ⟨((x : V) : H),part_domain_mem_ambient A V x⟩ := by
  exact A.mem_graph_snd_inj
    ((part_graph_iff A V x ((part A V) x)).mp ((part A V).mem_graph x))
    (A.mem_graph ⟨((x : V) : H),part_domain_mem_ambient A V x⟩) rfl

end WP.V5.Stage1.CriticalComplement
