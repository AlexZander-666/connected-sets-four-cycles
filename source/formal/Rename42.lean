import Partition42

/-! # Invariance of all three counts under renaming -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def rename (σ : α ≃ β) (E : Edges α) := E.image (Finset.image σ)

variable {E F C : Edges α} {T S : Finset α} {x y : α}
theorem image_inv (σ : α ≃ β) (S : Finset α) : (S.image σ).image σ.symm = S := by
  ext x
  simp
theorem im_inj (σ : α ≃ β) : Function.Injective (Finset.image σ : Finset α → Finset β) :=
  Function.LeftInverse.injective (g := Finset.image σ.symm) (image_inv σ)

theorem rename_inv (σ : α ≃ β) (E : Edges α) : rename σ.symm (rename σ E) = E := by
  unfold rename
  rw [image_image]
  simp only [Function.comp_def,image_inv,image_id']

omit [DecidableEq α] in
theorem rename_mono (σ : α ≃ β) (s : F ⊆ E) : rename σ F ⊆ rename σ E := image_subset_image s

theorem On.rename (g : On E S) (σ : α ≃ β) : On (Four.rename σ E) (S.image σ) := by
  intro e he
  obtain ⟨t,h,rfl⟩ := mem_image.mp he
  obtain ⟨x,hx,y,hy,n,rfl⟩ := g t h
  exact ⟨σ x, mem_image_of_mem _ hx, σ y, mem_image_of_mem _ hy,
    σ.injective.ne n,by simp⟩

theorem adj_rename (σ : α ≃ β) : adj (rename σ E) (σ x) (σ y) ↔ adj E x y := by
  have h := mem_image_of_mem (s:=E) (Finset.image σ) (a:=({x,y} : Finset α))
  constructor
  · intro e
    obtain ⟨t,ht,eq⟩ := mem_image.mp e
    have : t = ({x,y} : Finset α) := im_inj σ (eq.trans (by simp))
    rw [this] at ht
    exact ht
  · intro e
    simpa [adj,rename] using h e

theorem Conn.renamed (h : Conn E S) (σ : α ≃ β) : Conn (rename σ E) (S.image σ) := by
  refine ⟨h.1.image σ,?_⟩
  intro u hu v hv f hf
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact h.2 x hx y hy (fun i ↦ f (σ i))
    (fun i a j b e ↦ hf _ (mem_image_of_mem _ a) _ (mem_image_of_mem _ b)
      ((adj_rename σ).mpr e))

theorem N_rename_le (σ : α ≃ β) (E : Edges α) (S : Finset α) :
    N E S ≤ N (rename σ E) (S.image σ) := by
  apply card_le_card_of_injOn (Finset.image σ) _ (im_inj σ).injOn
  intro t ht
  obtain ⟨s,c⟩ := mem_family.mp ht
  exact mem_family.mpr ⟨image_subset_image s,c.renamed σ⟩

theorem N_rename (σ : α ≃ β) (E : Edges α) (S : Finset α) :
    N (rename σ E) (S.image σ) = N E S := by
  have h := N_rename_le σ.symm (rename σ E) (S.image σ)
  rw [rename_inv,image_inv] at h
  exact le_antisymm h (N_rename_le σ E S)

theorem image_erase' (σ : α ≃ β) (S : Finset α) (x : α) :
    (S.erase x).image σ = (S.image σ).erase (σ x) := by
  ext v
  simp only [mem_image,mem_erase]
  constructor
  · rintro ⟨i,⟨ne,a⟩,rfl⟩
    exact ⟨σ.injective.ne ne,i,a,rfl⟩
  · rintro ⟨n,i,a,rfl⟩
    exact ⟨i,⟨fun e ↦ n (congrArg _ e),a⟩,rfl⟩

theorem H_rename (σ : α ≃ β) (E : Edges α) (S : Finset α) (x : α) :
    H (rename σ E) (S.image σ) (σ x) = H E S x := by
  have h := N_rename σ E S
  rw [count_split _ _ (σ x), count_split E _ x, ← image_erase', N_rename] at h
  exact Nat.add_right_cancel h

theorem balanced.renamed (b : balanced E) (σ : α ≃ β) : balanced (rename σ E) := by
  intro f
  have eq : cut (rename σ E) f = (cut E (f ∘ σ)).image (Finset.image σ) := by
    ext z
    constructor
    · intro h
      obtain ⟨a,u⟩ := mem_cut.mp h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp a
      obtain ⟨x,hx,y,hy,p,q⟩ := u
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨t,mem_cut.mpr ⟨ht,i,hi,j,hj,p,q⟩,rfl⟩
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨a,x,hx,y,hy,p,q⟩ := mem_cut.mp ht
      exact mem_cut.mpr ⟨mem_image_of_mem _ a,σ x,mem_image_of_mem _ hx,
        σ y,mem_image_of_mem _ hy,p,q⟩
  rw [eq,card_image_of_injective _ (im_inj σ)]
  exact b _

theorem Circuit.renamed (c : Circuit C) (σ : α ≃ β) : Circuit (rename σ C) := by
  refine ⟨c.ne.image _, c.even.renamed σ,?_⟩
  intro R sr nr br
  have sub := rename_mono σ.symm sr
  rw [rename_inv] at sub
  have eq := c.min _ sub (nr.image _) (br.renamed σ.symm)
  rw [← eq]
  exact (rename_inv σ.symm R).symm

theorem D_rename_le (σ : α ≃ β) (E : Edges α) : D E ≤ D (rename σ E) := by
  have inj : Function.Injective (rename σ) :=
    Function.LeftInverse.injective (g:=rename σ.symm) (rename_inv σ)
  apply card_le_card_of_injOn (rename σ) _ inj.injOn
  intro C h
  obtain ⟨s,c⟩ := mem_cycles.mp h
  exact mem_cycles.mpr ⟨rename_mono σ s,c.renamed σ⟩

theorem D_rename (σ : α ≃ β) (E : Edges α) : D (rename σ E) = D E := by
  have h := D_rename_le σ.symm (rename σ E)
  rw [rename_inv] at h
  exact le_antisymm h (D_rename_le σ E)

end Four
