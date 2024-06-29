package main

import (
	"flag"
	"fmt"
	"log"
	"os"

	"github.com/rhartert/yacs/yacs"
	"github.com/rhartert/yacs/yacs/fzn"
)

type config struct {
	fznFile string
}

func parseConfig() (config, error) {
	flag.Parse()

	if flag.NArg() != 1 {
		return config{}, fmt.Errorf("missing fzn file")
	}
	return config{
		fznFile: flag.Arg(0),
	}, nil
}

func main() {
	cfg, err := parseConfig()
	if err != nil {
		log.Fatal(err)
	}

	file, err := os.Open(cfg.fznFile)
	if err != nil {
		log.Fatal(err)
	}

	solver := yacs.NewSover()
	if err := fzn.ParseFZN(solver, file); err != nil {
		log.Fatal(err)
	}
}
