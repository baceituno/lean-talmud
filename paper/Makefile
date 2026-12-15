TEX = main
OUT = Formalizing_the_Babylonian_Talmud_ICML.pdf

.PHONY: all clean

all: $(OUT)

$(OUT): main.tex preamble.tex framework.tex experiments.tex appendix.tex references.bib figures/fig_kernels_funnel.pdf figures/fig_tractate_landscape.pdf figures/fig_calibration_checker.pdf
	pdflatex -interaction=nonstopmode $(TEX).tex
	bibtex $(TEX)
	pdflatex -interaction=nonstopmode $(TEX).tex
	pdflatex -interaction=nonstopmode $(TEX).tex
	cp $(TEX).pdf $(OUT)

clean:
	rm -f $(TEX).aux $(TEX).bbl $(TEX).blg $(TEX).log $(TEX).out $(TEX).toc $(TEX).pdf $(OUT)
